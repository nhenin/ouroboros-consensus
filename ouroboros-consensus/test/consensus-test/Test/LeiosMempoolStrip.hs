-- | Pure tests for the announced-endorser-block mempool strip
-- ("LeiosMempoolStrip").
--
-- The strip's decision logic runs against 'StripEnv', so these tests need
-- no database and no real mempool: a list stands for the mempool, an
-- association list for the known endorser-block bodies, and every removal
-- is recorded. Concrete example cases for readability, plus QuickCheck
-- properties for the matching invariants.
module Test.LeiosMempoolStrip (tests) where

import qualified Data.ByteString.Char8 as BS8
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Data.List ((\\))
import qualified Data.List.NonEmpty as NE
import qualified Data.Set as Set
import LeiosDemoDb (LeiosEbNotification (..))
import LeiosDemoTypes (EbHash (..), LeiosPoint (..), TxHash (..))
import LeiosMempoolStrip
  ( StripEnv (..)
  , carriedByAnnouncement
  , stripOnNotification
  )
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck
  ( Property
  , counterexample
  , forAll
  , sublistOf
  , testProperty
  )
import qualified Test.Tasty.QuickCheck as QC

tests :: TestTree
tests =
  testGroup
    "LeiosMempoolStrip"
    [ testGroup
        "carriedByAnnouncement"
        [ testCase "picks exactly the announced transactions, in mempool order" carriedPicksAnnouncedInOrder
        , testCase "a transaction no endorser block can carry is never picked" carriedIgnoresUnhashable
        , testProperty "picked transactions are announced; unpicked ones are not" prop_carriedPartitionsOnAnnouncement
        ]
    , testGroup
        "stripOnNotification"
        [ testCase "body arrival strips the announced transactions and nothing else" bodyArrivalStripsAnnounced
        , testCase "closure completion strips the same way" closureCompletionStripsAnnounced
        , testCase "an unknown body strips nothing" unknownBodyStripsNothing
        , testCase "nothing carried, no removal call" disjointMempoolNoRemovalCall
        , testCase "a second notification after the strip removes nothing" secondNotificationRemovesNothing
        ]
    ]

{-------------------------------------------------------------------------------
  Builders

  A transaction is its label: the label doubles as the hash an endorser
  block would refer to it by (@hashOf@) and as the mempool id we remove by.
  A label starting with @x@ has no such hash — the era of that transaction
  never appears in an endorser block.
-------------------------------------------------------------------------------}

type Tx = String

hashOf :: Tx -> Maybe TxHash
hashOf tx = case tx of
  'x' : _ -> Nothing
  _ -> Just (MkTxHash (BS8.pack tx))

asMempool :: [Tx] -> [(Maybe TxHash, Tx)]
asMempool txs = [(hashOf tx, tx) | tx <- txs]

announcing :: [Tx] -> Set.Set TxHash
announcing txs = Set.fromList [h | Just h <- map hashOf txs]

pointA :: LeiosPoint
pointA = MkLeiosPoint 7 (MkEbHash (BS8.pack "eb-a"))

-- | An environment over one known endorser-block body and a mutable
-- mempool; every 'removeTxs' call is recorded and applied.
envOver :: IORef [Tx] -> IORef [[Tx]] -> [Tx] -> StripEnv IO Tx
envOver mempoolRef removalsRef bodyTxs =
  StripEnv
    { announcedTxs = \point ->
        pure $
          if point == pointA
            then [h | Just h <- map hashOf bodyTxs]
            else []
    , mempoolTxs = asMempool <$> readIORef mempoolRef
    , removeTxs = \txids -> do
        modifyIORef' removalsRef (<> [NE.toList txids])
        modifyIORef' mempoolRef (\\ NE.toList txids)
    , traceStripped = \_point _n -> pure ()
    }

-- | Run one notification against a mempool holding @mempoolTxs0@ while the
-- body of 'pointA' is @bodyTxs@; return the recorded removal calls and the
-- mempool afterwards.
stripped :: [Tx] -> [Tx] -> LeiosEbNotification -> IO ([[Tx]], [Tx])
stripped mempoolTxs0 bodyTxs notification = do
  mempoolRef <- newIORef mempoolTxs0
  removalsRef <- newIORef []
  stripOnNotification (envOver mempoolRef removalsRef bodyTxs) notification
  (,) <$> readIORef removalsRef <*> readIORef mempoolRef

{-------------------------------------------------------------------------------
  carriedByAnnouncement — example cases
-------------------------------------------------------------------------------}

carriedPicksAnnouncedInOrder :: Assertion
carriedPicksAnnouncedInOrder =
  carriedByAnnouncement (announcing ["u2", "o1"]) (asMempool ["u1", "u2", "o1", "o2"])
    @?= ["u2", "o1"]

carriedIgnoresUnhashable :: Assertion
carriedIgnoresUnhashable =
  carriedByAnnouncement (announcing ["u1", "o1"]) (asMempool ["x1", "u1"])
    @?= ["u1"]

prop_carriedPartitionsOnAnnouncement :: Property
prop_carriedPartitionsOnAnnouncement =
  forAll (sublistOf universe) $ \announced ->
    forAll (sublistOf universe) $ \mempool ->
      let carried = carriedByAnnouncement (announcing announced) (asMempool mempool)
       in counterexample ("carried: " <> show carried) $
            QC.conjoin
              [ QC.property $ all (`elem` announced) carried
              , QC.property $
                  all
                    (\tx -> hashOf tx == Nothing || notElem tx announced)
                    (mempool \\ carried)
              ]
 where
  universe = ["u1", "u2", "u3", "o1", "o2", "x1", "x2"]

{-------------------------------------------------------------------------------
  stripOnNotification — example cases
-------------------------------------------------------------------------------}

-- | The announced transactions leave the mempool; the rest stay.
bodyArrivalStripsAnnounced :: Assertion
bodyArrivalStripsAnnounced = do
  (removals, mempool) <-
    stripped ["u1", "u2", "o1", "o2"] ["u2", "o1"] (AcquiredEb pointA 100)
  removals @?= [["u2", "o1"]]
  mempool @?= ["u1", "o2"]

-- | 'AcquiredEbTxs' (closure complete) strips exactly like 'AcquiredEb'.
closureCompletionStripsAnnounced :: Assertion
closureCompletionStripsAnnounced = do
  (removals, mempool) <-
    stripped ["u1", "u2", "o1", "o2"] ["u2", "o1"] (AcquiredEbTxs pointA)
  removals @?= [["u2", "o1"]]
  mempool @?= ["u1", "o2"]

-- | A notification for a block whose body is not stored yet must not touch
-- the mempool.
unknownBodyStripsNothing :: Assertion
unknownBodyStripsNothing = do
  let elsewhere = MkLeiosPoint 9 (MkEbHash (BS8.pack "eb-b"))
  (removals, mempool) <-
    stripped ["u1", "o1"] ["u1", "o1"] (AcquiredEb elsewhere 100)
  removals @?= []
  mempool @?= ["u1", "o1"]

-- | A disjoint mempool yields no removal call at all (not an empty one —
-- 'removeTxs' takes a non-empty list by design).
disjointMempoolNoRemovalCall :: Assertion
disjointMempoolNoRemovalCall = do
  (removals, mempool) <-
    stripped ["u1", "o1"] ["u9", "o9"] (AcquiredEb pointA 100)
  removals @?= []
  mempool @?= ["u1", "o1"]

-- | The strip is idempotent: the closure-completion notification arriving
-- after the body-arrival strip finds nothing left to remove.
secondNotificationRemovesNothing :: Assertion
secondNotificationRemovesNothing = do
  mempoolRef <- newIORef ["u1", "u2", "o1"]
  removalsRef <- newIORef []
  let env = envOver mempoolRef removalsRef ["u2", "o1"]
  stripOnNotification env (AcquiredEb pointA 100)
  stripOnNotification env (AcquiredEbTxs pointA)
  removals <- readIORef removalsRef
  mempool <- readIORef mempoolRef
  removals @?= [["u2", "o1"]]
  mempool @?= ["u1"]
