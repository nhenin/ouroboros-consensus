{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Strip announced endorser blocks from the mempool.
--
-- Once a node knows which transactions an announced endorser block
-- carries, those transactions leave its mempool: they are already on
-- their way on-chain through the certification pipeline, and leaving
-- them selectable would let a later ranking block carry one of them a
-- second time — the certified batch would then replay a spent input and
-- become unappliable on every node, stalling the optimistic lane (only
-- one endorser block is in flight at a time).
--
-- The strip listens to the same local notifications as the voting loop:
-- 'AcquiredEb' fires as soon as the block's body (its transaction hash
-- list) is stored — on the forger at forge time, on every other node
-- right after the small body download — and 'AcquiredEbTxs' fires again
-- when the full closure completes (a harmless second pass; the strip is
-- idempotent). A short window remains between the announcement reaching
-- a node and its body download: a ranking block forged inside that
-- window can still replay a carried transaction. Closing it entirely
-- would need selection-time coordination; the certification-time mempool
-- re-validation remains the final safety net.
module LeiosMempoolStrip (module LeiosMempoolStrip) where

import Control.Concurrent.Class.MonadSTM.Strict (readTChan)
import Control.Monad (forM_, forever)
import Control.Tracer (Tracer, traceWith)
import Data.List.NonEmpty (NonEmpty)
import qualified Data.List.NonEmpty as NE
import Data.Set (Set)
import qualified Data.Set as Set
import LeiosDemoDb (LeiosDbConnection (..), LeiosDbHandle (..), LeiosEbNotification (..))
import LeiosDemoTypes (LeiosPoint (..), TraceLeiosKernel (..), TxHash)
import Ouroboros.Consensus.Ledger.SupportsMempool
  ( GenTx
  , GenTxId
  , HasTxId (txId)
  , LedgerSupportsMempool (txForgetValidated, txLeiosHash)
  )
import Ouroboros.Consensus.Mempool.API (Mempool (..), MempoolSnapshot (..))
import Ouroboros.Consensus.Util.IOLike (IOLike, atomically)

-- * The strip, against abstract capabilities

-- | What the strip needs from the node. Kept abstract so the decision
-- logic tests without a database or a real mempool.
data StripEnv m txid = StripEnv
  { announcedTxs :: LeiosPoint -> m [TxHash]
  -- ^ The transactions the announced endorser block carries (its body's
  -- hash list); @[]@ while the body is still unknown.
  , mempoolTxs :: m [(Maybe TxHash, txid)]
  -- ^ Every mempool transaction with the hash an endorser block would
  -- refer to it by ('Nothing' for transactions no endorser block can carry).
  , removeTxs :: NonEmpty txid -> m ()
  -- ^ Remove the given transactions from the mempool, valid or not.
  , traceStripped :: LeiosPoint -> Int -> m ()
  }

-- | React to one endorser-block notification: whatever of the announced
-- block's contents sits in the mempool leaves it. Nothing to remove —
-- no removal call.
stripOnNotification :: Monad m => StripEnv m txid -> LeiosEbNotification -> m ()
stripOnNotification StripEnv{announcedTxs, mempoolTxs, removeTxs, traceStripped} notification = do
  announced <- Set.fromList <$> announcedTxs point
  carried <- carriedByAnnouncement announced <$> mempoolTxs
  forM_ (NE.nonEmpty carried) $ \txids -> do
    removeTxs txids
    traceStripped point (NE.length txids)
 where
  point = case notification of
    AcquiredEb p _size -> p
    AcquiredEbTxs p -> p

-- | The mempool transactions an announced endorser block carries.
carriedByAnnouncement :: Set TxHash -> [(Maybe TxHash, txid)] -> [txid]
carriedByAnnouncement announced txs =
  [txid | (Just h, txid) <- txs, h `Set.member` announced]

-- * The long-running thread

-- | Subscribe to local endorser-block notifications and strip on each.
runLeiosMempoolStrip ::
  forall m blk.
  (IOLike m, LedgerSupportsMempool blk, HasTxId (GenTx blk)) =>
  Tracer m TraceLeiosKernel ->
  LeiosDbHandle m ->
  Mempool m blk ->
  m ()
runLeiosMempoolStrip tracer leiosDB mempool = do
  chan <- subscribeEbNotifications leiosDB
  db <- open leiosDB
  let env :: StripEnv m (GenTxId blk)
      env =
        StripEnv
          { announcedTxs = \point ->
              map fst <$> leiosDbLookupEbBody db (pointEbHash point)
          , mempoolTxs = do
              snapshot <- atomically (getSnapshot mempool)
              pure
                [ (txLeiosHash tx, txId tx)
                | (validated, _ticket, _measure) <- snapshotTxs snapshot
                , let tx = txForgetValidated validated
                ]
          , removeTxs = removeTxsEvenIfValid mempool
          , traceStripped = \point n ->
              traceWith tracer $
                TraceLeiosMempoolStripped{strippedEbPoint = point, strippedTxCount = n}
          }
  forever $ atomically (readTChan chan) >>= stripOnNotification env
