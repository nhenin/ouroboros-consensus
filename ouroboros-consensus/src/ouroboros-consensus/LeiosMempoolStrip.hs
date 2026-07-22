{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | Strip announced endorser blocks from the mempool — and give a
-- superseded block's transactions back.
--
-- Once a node knows which transactions an announced endorser block
-- carries, those transactions leave its mempool: they are already on
-- their way on-chain through the certification pipeline, and leaving
-- them selectable would let a later ranking block carry one of them a
-- second time — the certified batch would then replay a spent input and
-- become unappliable on every node, stalling the optimistic lane (only
-- one endorser block is in flight at a time).
--
-- The strip alone turns a missed certification into a permanent loss: a
-- block superseded before its certificate lands never applies, and its
-- transactions sit in no mempool any more. So the strip carries its own
-- inverse: when a new announcement replaces one that never applied, the
-- replaced block's transactions are offered back to the mempool
-- (decoded from the closure the node already stores). The mempool's own
-- admission is the arbiter — transactions of a block that did certify
-- are rejected as already spent, stranded ones re-enter and ride a
-- later endorser block. A certification miss is a delay again, not a
-- loss.
--
-- The strip listens to the same local notifications as the voting loop:
-- 'AcquiredEb' fires as soon as the block's body (its transaction hash
-- list) is stored — on the forger at forge time, on every other node
-- right after the small body download — and 'AcquiredEbTxs' fires again
-- when the full closure completes. A late-completing closure of an
-- already-superseded block is deliberately NOT stripped: its
-- transactions were just given back. A short window remains between the
-- announcement reaching a node and its body download: a ranking block
-- forged inside that window can still replay a carried transaction.
-- Closing it entirely would need selection-time coordination; the
-- certification-time mempool re-validation remains the final safety net.
module LeiosMempoolStrip (module LeiosMempoolStrip) where

import Control.Concurrent.Class.MonadSTM.Strict (readTChan)
import Control.Monad (forM_)
import Data.List.NonEmpty (NonEmpty)
import qualified Data.List.NonEmpty as NE
import Data.Maybe (mapMaybe)
import Data.Set (Set)
import qualified Data.Set as Set
import Control.Tracer (Tracer, traceWith)
import LeiosDemoDb (LeiosDbConnection (..), LeiosDbHandle (..), LeiosEbNotification (..))
import LeiosDemoTypes (LeiosPoint (..), TraceLeiosKernel (..), TxHash)
import Ouroboros.Consensus.Ledger.SupportsMempool
  ( GenTx
  , GenTxId
  , HasTxId (txId)
  , LedgerSupportsMempool (txForgetValidated, txFromLeiosBytes, txLeiosHash)
  )
import Ouroboros.Consensus.Mempool.API
  ( Mempool (..)
  , MempoolSnapshot (..)
  , addTxs
  , isMempoolTxAdded
  )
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
  , readmitTxs :: LeiosPoint -> m Int
  -- ^ Offer a superseded endorser block's transactions back to the
  -- mempool; returns how many it accepted (none when the block had in
  -- fact certified — its transactions are already on-chain).
  , traceStripped :: LeiosPoint -> Int -> m ()
  , traceReadmitted :: LeiosPoint -> Int -> m ()
  }

-- | The one announced endorser block this node currently holds stripped.
newtype StripState = StripState (Maybe LeiosPoint)
  deriving (Eq, Show)

stripStateEmpty :: StripState
stripStateEmpty = StripState Nothing

-- | React to one endorser-block notification.
--
-- A body arrival for a NEW block supersedes the previous announcement:
-- the previous block's transactions are offered back first, then the new
-- block's contents are stripped. A closure completion only re-strips the
-- block that is still current — stripping a superseded block's late
-- closure would take back what was just returned.
stripOnNotification ::
  Monad m => StripEnv m txid -> StripState -> LeiosEbNotification -> m StripState
stripOnNotification env (StripState current) = \case
  AcquiredEb point _size
    | current == Just point -> do
        strip env point
        pure (StripState current)
    | otherwise -> do
        forM_ current $ \previous -> do
          n <- readmitTxs env previous
          traceReadmitted env previous n
        strip env point
        pure (StripState (Just point))
  AcquiredEbTxs point
    | current == Just point -> do
        strip env point
        pure (StripState current)
    | otherwise -> pure (StripState current)

-- | Whatever of the announced block's contents sits in the mempool
-- leaves it. Nothing to remove — no removal call.
strip :: Monad m => StripEnv m txid -> LeiosPoint -> m ()
strip StripEnv{announcedTxs, mempoolTxs, removeTxs, traceStripped} point = do
  announced <- Set.fromList <$> announcedTxs point
  carried <- carriedByAnnouncement announced <$> mempoolTxs
  forM_ (NE.nonEmpty carried) $ \txids -> do
    removeTxs txids
    traceStripped point (NE.length txids)

-- | The mempool transactions an announced endorser block carries.
carriedByAnnouncement :: Set TxHash -> [(Maybe TxHash, txid)] -> [txid]
carriedByAnnouncement announced txs =
  [txid | (Just h, txid) <- txs, h `Set.member` announced]

-- * The long-running thread

-- | Subscribe to local endorser-block notifications and run the strip on
-- each, threading the current-announcement state through.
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
          , readmitTxs = \point ->
              leiosDbQueryCompletedEbByPoint db point >>= \case
                Nothing -> pure 0
                Just closure ->
                  offerBack (mapMaybe (txFromLeiosBytes . snd) closure)
          , traceStripped = \point n ->
              traceWith tracer $
                TraceLeiosMempoolStripped{strippedEbPoint = point, strippedTxCount = n}
          , traceReadmitted = \point n ->
              traceWith tracer $
                TraceLeiosMempoolReadmitted{readmittedEbPoint = point, readmittedTxCount = n}
          }
  let go st =
        atomically (readTChan chan)
          >>= stripOnNotification env st
          >>= go
  go stripStateEmpty
 where
  -- Offer a probe sample spread across the closure first: strip outcomes
  -- are per-block, so one accepted transaction proves the block never
  -- applied and the rest is worth offering too; a fully rejected sample
  -- means the block certified (or nothing could re-enter at today's
  -- quotes) and thousands of doomed validations are skipped.
  offerBack :: [GenTx blk] -> m Int
  offerBack txs = do
    let stride = max 1 (length txs `div` probeSize)
        indexed = zip [0 :: Int ..] txs
        probe = [tx | (i, tx) <- indexed, i `mod` stride == 0]
        rest = [tx | (i, tx) <- indexed, i `mod` stride /= 0]
    accepted <- countAccepted probe
    if accepted == 0
      then pure 0
      else (accepted +) <$> countAccepted rest

  probeSize :: Int
  probeSize = 10

  countAccepted :: [GenTx blk] -> m Int
  countAccepted [] = pure 0
  countAccepted txs =
    length . filter isMempoolTxAdded <$> addTxs mempool txs
