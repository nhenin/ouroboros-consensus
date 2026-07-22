-- | Pure tests for the announced-endorser-block mempool strip and its
-- inverse, the superseded-block readmission ("LeiosMempoolStrip").
--
-- The strip's decision logic runs against 'StripEnv', so these tests need
-- no database and no real mempool: a list stands for the mempool, an
-- association list for the known endorser-block bodies, and every removal
-- and readmission is recorded. Concrete example cases for readability,
-- plus QuickCheck properties for the matching invariants.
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
  , StripState
  , carriedByAnnouncement
  , stripOnNotification
  , stripStateEmpty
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
        , testCase "the current block's closure completion strips the same way" closureCompletionStripsAnnounced
        , testCase "an unknown body strips nothing" unknownBodyStripsNothing
        , testCase "nothing carried, no removal call" disjointMempoolNoRemovalCall
        , testCase "a second notification for the same block readmits nothing" sameBlockNeverReadmits
        ]
    , testGroup
        "supersession"
        [ testCase "a new announcement readmits the previous block, then strips the new one" supersessionReadmitsThenStrips
        , testCase "a superseded block's late closure strips nothing" lateClosureOfSupersededIsIgnored
        , testCase "the readmitted count reaches the trace" readmittedCountIsTraced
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

pointA, pointB :: LeiosPoint
pointA = MkLeiosPoint 7 (MkEbHash (BS8.pack "eb-a"))
pointB = MkLeiosPoint 9 (MkEbHash (BS8.pack "eb-b"))

-- | Everything one test run records: the removal calls, the readmission
-- calls, the trace calls, and the mempool afterwards.
data Run = Run
  { removals :: [[Tx]]
  , readmissions :: [LeiosPoint]
  , readmittedTraces :: [(LeiosPoint, Int)]
  , mempoolAfter :: [Tx]
  }

-- | An environment over known endorser-block bodies and a mutable mempool.
-- 'removeTxs' is recorded and applied; 'readmitTxs' is recorded and puts
-- the block's transactions back into the mempool (returning their count),
-- as the real mempool would for a block that never applied.
envOver ::
  IORef [Tx] ->
  IORef [[Tx]] ->
  IORef [LeiosPoint] ->
  IORef [(LeiosPoint, Int)] ->
  [(LeiosPoint, [Tx])] ->
  StripEnv IO Tx
envOver mempoolRef removalsRef readmitRef tracesRef bodies =
  StripEnv
    { announcedTxs = \point ->
        pure [h | Just h <- map hashOf (bodyOf point)]
    , mempoolTxs = asMempool <$> readIORef mempoolRef
    , removeTxs = \txids -> do
        modifyIORef' removalsRef (<> [NE.toList txids])
        modifyIORef' mempoolRef (\\ NE.toList txids)
    , readmitTxs = \point -> do
        modifyIORef' readmitRef (<> [point])
        let back = bodyOf point
        modifyIORef' mempoolRef (<> back)
        pure (length back)
    , traceStripped = \_point _n -> pure ()
    , traceReadmitted = \point n -> modifyIORef' tracesRef (<> [(point, n)])
    }
 where
  bodyOf point = maybe [] id (lookup point bodies)

-- | Run a sequence of notifications from the empty state; return what was
-- recorded and the final state.
running ::
  [Tx] -> [(LeiosPoint, [Tx])] -> [LeiosEbNotification] -> IO (Run, StripState)
running mempool0 bodies notifications = do
  mempoolRef <- newIORef mempool0
  removalsRef <- newIORef []
  readmitRef <- newIORef []
  tracesRef <- newIORef []
  let env = envOver mempoolRef removalsRef readmitRef tracesRef bodies
      step st notification = stripOnNotification env st notification
  final <- foldMLeft step stripStateEmpty notifications
  run <-
    Run
      <$> readIORef removalsRef
      <*> readIORef readmitRef
      <*> readIORef tracesRef
      <*> readIORef mempoolRef
  pure (run, final)
 where
  foldMLeft f = go
   where
    go st [] = pure st
    go st (x : xs) = f st x >>= (`go` xs)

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
  (run, _) <-
    running ["u1", "u2", "o1", "o2"] [(pointA, ["u2", "o1"])] [AcquiredEb pointA 100]
  removals run @?= [["u2", "o1"]]
  mempoolAfter run @?= ["u1", "o2"]
  readmissions run @?= []

-- | 'AcquiredEbTxs' for the block just announced strips like 'AcquiredEb'.
closureCompletionStripsAnnounced :: Assertion
closureCompletionStripsAnnounced = do
  (run, _) <-
    running
      ["u1", "u2", "o1", "o2"]
      [(pointA, ["u2", "o1"])]
      [AcquiredEb pointA 100, AcquiredEbTxs pointA]
  removals run @?= [["u2", "o1"]]
  mempoolAfter run @?= ["u1", "o2"]

-- | A notification for a block whose body is not stored yet must not touch
-- the mempool.
unknownBodyStripsNothing :: Assertion
unknownBodyStripsNothing = do
  (run, _) <- running ["u1", "o1"] [] [AcquiredEb pointB 100]
  removals run @?= []
  mempoolAfter run @?= ["u1", "o1"]

-- | A disjoint mempool yields no removal call at all (not an empty one —
-- 'removeTxs' takes a non-empty list by design).
disjointMempoolNoRemovalCall :: Assertion
disjointMempoolNoRemovalCall = do
  (run, _) <-
    running ["u1", "o1"] [(pointA, ["u9", "o9"])] [AcquiredEb pointA 100]
  removals run @?= []
  mempoolAfter run @?= ["u1", "o1"]

-- | Body then closure of the same block: one strip, and never a readmission.
sameBlockNeverReadmits :: Assertion
sameBlockNeverReadmits = do
  (run, _) <-
    running
      ["u1", "u2", "o1"]
      [(pointA, ["u2", "o1"])]
      [AcquiredEb pointA 100, AcquiredEb pointA 100, AcquiredEbTxs pointA]
  removals run @?= [["u2", "o1"]]
  readmissions run @?= []
  mempoolAfter run @?= ["u1"]

{-------------------------------------------------------------------------------
  supersession
-------------------------------------------------------------------------------}

-- | A new announcement gives the previous block's transactions back, then
-- strips the new block's — so a transaction in both leaves again.
supersessionReadmitsThenStrips :: Assertion
supersessionReadmitsThenStrips = do
  (run, _) <-
    running
      ["u1", "u2", "o1", "o2"]
      [(pointA, ["u2", "o1"]), (pointB, ["o2"])]
      [AcquiredEb pointA 100, AcquiredEb pointB 100]
  readmissions run @?= [pointA]
  removals run @?= [["u2", "o1"], ["o2"]]
  -- pointA's transactions are back, pointB's are gone.
  mempoolAfter run @?= ["u1", "u2", "o1"]

-- | The superseded block's closure completing late must not strip the
-- transactions that were just given back.
lateClosureOfSupersededIsIgnored :: Assertion
lateClosureOfSupersededIsIgnored = do
  (run, _) <-
    running
      ["u1", "u2", "o1", "o2"]
      [(pointA, ["u2", "o1"]), (pointB, ["o2"])]
      [AcquiredEb pointA 100, AcquiredEb pointB 100, AcquiredEbTxs pointA]
  -- Same outcome as without the late closure: pointA's txs stay back.
  mempoolAfter run @?= ["u1", "u2", "o1"]
  removals run @?= [["u2", "o1"], ["o2"]]

-- | What the mempool accepted back is what the trace reports.
readmittedCountIsTraced :: Assertion
readmittedCountIsTraced = do
  (run, _) <-
    running
      ["u1", "u2", "o1"]
      [(pointA, ["u2", "o1"]), (pointB, [])]
      [AcquiredEb pointA 100, AcquiredEb pointB 100]
  readmittedTraces run @?= [(pointA, 2)]
