-- | Pure tests for the two-lane forge-selection policy
-- ('Ouroboros.Consensus.Mempool.Lanes').
--
-- These pin down the v1 dynamic-pricing lane rules with no ledger, UTxO-HD, or
-- devnet machinery: concrete example cases for readability, plus QuickCheck
-- properties for the invariants that must hold over any lane configuration.
module Test.Consensus.Mempool.Lanes (tests) where

import Data.List (nub, sort)
import Data.Word (Word32, Word64)
import Ouroboros.Consensus.Ledger.SupportsMempool
  ( ByteSize32 (..)
  , IgnoringOverflow (..)
  , MempoolLane (..)
  )
import Ouroboros.Consensus.Mempool.Lanes
import Ouroboros.Consensus.Mempool.TxSeq (TicketNo (..), TxTicket (..))
import qualified Ouroboros.Consensus.Mempool.TxSeq as TxSeq
import Test.Tasty
import Test.Tasty.HUnit
import Test.Tasty.QuickCheck
  ( Gen
  , Property
  , choose
  , counterexample
  , forAll
  , frequency
  , testProperty
  )

tests :: TestTree
tests =
  testGroup
    "Lanes"
    [ testGroup
        "selectForForge"
        [ testCase "regular block is urgent-only; endorser block takes optimistic" regularBlockUrgentEndorserOptimistic
        , testCase "regular block takes urgent up to its size limit" regularBlockTakesUrgentWithinLimit
        , testCase "one block's worth of the remainder is held for the next regular block" remainderWithinReserveIsHeldBack
        , testCase "urgent overflow beyond the reserve rides the endorser block" urgentOverflowRidesBeyondTheReserve
        , testCase "endorser block takes optimistic up to its size limit" endorserBlockTakesOptimisticWithinLimit
        , testCase "riders gate off: endorser block stays optimistic-only" ridersGateKeepsEndorserBlockOptimisticOnly
        , testCase "endorser block is empty when the era has no EB capacity" endorserBlockIsEmptyWithoutCapacity
        , testProperty "regular block never exceeds its size limit" prop_regularBlockWithinLimit
        , testProperty "regular block is always urgent-only" prop_regularBlockUrgentOnly
        , testProperty "endorser block is the FIFO merge of the urgent overflow and the optimistic lane" prop_endorserBlockFifoMerged
        , testProperty "the express reserve holds back exactly one block's worth" prop_expressReserveArithmetic
        , testProperty "no transaction is selected into both blocks" prop_blocksAreDisjoint
        , testCase "endorser block is withheld below the min-fill threshold" endorserBlockWithheldBelowMinFill
        , testCase "endorser block issues exactly on the min-fill threshold" endorserBlockIssuesOnMinFill
        , testProperty "min-fill: withheld exactly when worth less than half a regular block" prop_minFillWithholding
        , testCase "age escape: a below-threshold endorser block issues after K ranking blocks" endorserBlockIssuesBelowMinFillOnAgeEscape
        , testCase "age escape: an empty lane still issues nothing" ageEscapeIssuesNothingFromAnEmptyLane
        ]
    , testGroup
        "summariseForgeSelection"
        [ testCase "counts urgent in the RB and optimistic in the EB" summaryCountsUrgentRbOptimisticEb
        , testProperty "counts match the forge selection" prop_summaryMatchesSelection
        ]
    , testGroup
        "lanes"
        [ testCase "capacities are independent and additive" capacitiesAreIndependentAndAdditive
        , testCase "logical order is urgent then optimistic by ticket" logicalOrderIsUrgentThenOptimistic
        , testCase "diffusion-time budget splits 1/4 urgent, 3/4 optimistic" timeBudgetSplitsAsymmetrically
        ]
    ]

{-------------------------------------------------------------------------------
  Builders

  A transaction is just a label and every transaction has size 1, so a capacity
  of @n@ bytes means @n@ transactions. A label starting with @u@ is urgent,
  anything else optimistic — mirroring how the real classifier reads
  @dtbInclusion@.
-------------------------------------------------------------------------------}

type Sz = IgnoringOverflow ByteSize32

type Tx = String

sz :: Word32 -> Sz
sz = IgnoringOverflow . ByteSize32

bytes :: Sz -> Word32
bytes = unByteSize32 . unIgnoringOverflow

ticket :: Word64 -> Tx -> TxTicket Sz Tx
ticket n tx =
  TxTicket{txTicketTx = tx, txTicketNo = TicketNo n, txTicketSize = sz 1}

lanesOf :: [TxTicket Sz Tx] -> [TxTicket Sz Tx] -> MempoolLanes Sz Tx
lanesOf urgent optimistic =
  MempoolLanes (TxSeq.fromList urgent) (TxSeq.fromList optimistic)

-- | Build lanes from plain counts: @urgentCount@ urgent txs (@u1@, @u2@, …) then
-- @optimisticCount@ optimistic ones (@o1@, @o2@, …), with sequential tickets.
mkLanes :: Int -> Int -> MempoolLanes Sz Tx
mkLanes urgentCount optimisticCount =
  lanesOf
    [ticket (fromIntegral i) ("u" <> show i) | i <- [1 .. urgentCount]]
    [ticket (fromIntegral (urgentCount + j)) ("o" <> show j) | j <- [1 .. optimisticCount]]

labels :: [TxTicket Sz Tx] -> [Tx]
labels = map txTicketTx

-- | Classify a ticket by its label prefix, as the real classifier reads
-- @dtbInclusion@.
laneOf :: TxTicket Sz Tx -> MempoolLane
laneOf txTicket = case txTicketTx txTicket of
  'u' : _ -> UrgentLane
  _ -> OptimisticLane

{-------------------------------------------------------------------------------
  selectForForge — example cases
-------------------------------------------------------------------------------}

-- | The regular block carries the urgent lane; with no urgent remainder the
-- endorser block is purely optimistic. No optimistic tx fills the regular
-- block, even when it has spare room.
regularBlockUrgentEndorserOptimistic :: Assertion
regularBlockUrgentEndorserOptimistic = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2"]
          [ticket 3 "o1", ticket 4 "o2", ticket 5 "o3"]
      sel = selectForForge (sz 4) (Just (sz 10)) 0 True lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1", "u2"]
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3"]
  bytes (forgeRegularBlockSize sel) @?= 2

-- | The regular block takes the urgent prefix that fits the RB limit.
regularBlockTakesUrgentWithinLimit :: Assertion
regularBlockTakesUrgentWithinLimit = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2", ticket 3 "u3"]
          [ticket 4 "o1", ticket 5 "o2"]
      sel = selectForForge (sz 2) (Just (sz 10)) 0 True lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1", "u2"]

-- | A remainder that fits one block's worth stays OUT of the endorser block:
-- it is first in line for the next regular block, keeping the express lane
-- fed (and its instant service sold at the premium).
remainderWithinReserveIsHeldBack :: Assertion
remainderWithinReserveIsHeldBack = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2", ticket 3 "u3"]
          [ticket 4 "o1", ticket 5 "o2"]
      sel = selectForForge (sz 2) (Just (sz 10)) 0 True lanes
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2"]
  forgeUrgentInEndorserBlock sel @?= 0
  -- u3 is neither in the regular block nor aboard: it waits for the next one
  forgeUrgentWaiting sel @?= 3

-- | Only the overflow BEYOND the reserve rides, in arrival order ahead of
-- optimistic txs that came later (the CIP's FIFO merge). The reserve is the
-- NEWEST slice of the remainder, so the endorser block stays a
-- dependency-closed prefix of the arrival order.
urgentOverflowRidesBeyondTheReserve :: Assertion
urgentOverflowRidesBeyondTheReserve = do
  let lanes =
        lanesOf
          [ticket n ("u" <> show n) | n <- [1 .. 5]]
          [ticket 6 "o1"]
      sel = selectForForge (sz 2) (Just (sz 10)) 0 True lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1", "u2"]
  -- u4, u5 are the reserve (the newest); u3 overflows and rides ahead of o1
  labels (forgeEndorserBlockTxs sel) @?= ["u3", "o1"]
  forgeUrgentInEndorserBlock sel @?= 1

-- | The endorser block takes the optimistic prefix that fits the EB limit.
endorserBlockTakesOptimisticWithinLimit :: Assertion
endorserBlockTakesOptimisticWithinLimit = do
  let lanes =
        lanesOf
          [ticket 1 "u1"]
          [ticket 2 "o1", ticket 3 "o2", ticket 4 "o3", ticket 5 "o4"]
      sel = selectForForge (sz 1) (Just (sz 3)) 0 True lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1"]
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3"]

-- | With riders gated off, the endorser block is optimistic-only — the
-- pre-merge behaviour production runs until the mempool strip lands.
ridersGateKeepsEndorserBlockOptimisticOnly :: Assertion
ridersGateKeepsEndorserBlockOptimisticOnly = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2", ticket 3 "u3"]
          [ticket 4 "o1", ticket 5 "o2"]
      sel = selectForForge (sz 2) (Just (sz 10)) 0 False lanes
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2"]
  forgeUrgentInEndorserBlock sel @?= 0

-- | Without an endorser block the optimistic lane is not forged at all — it no
-- longer fills the regular block.
endorserBlockIsEmptyWithoutCapacity :: Assertion
endorserBlockIsEmptyWithoutCapacity = do
  let lanes = lanesOf [ticket 1 "u1"] [ticket 2 "o1", ticket 3 "o2"]
      sel = selectForForge (sz 10) Nothing 0 True lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1"]
  labels (forgeEndorserBlockTxs sel) @?= []

{-------------------------------------------------------------------------------
  selectForForge — properties
-------------------------------------------------------------------------------}

-- | @(urgentCount, optimisticCount, rbLimit, maybe ebLimit)@.
genScenario :: Gen (Int, Int, Word32, Maybe Word32)
genScenario = do
  urgentCount <- choose (0, 8)
  optimisticCount <- choose (0, 8)
  rbLimit <- choose (0, 10)
  mayEbLimit <- frequency [(1, pure Nothing), (3, Just <$> choose (0, 10))]
  pure (urgentCount, optimisticCount, rbLimit, mayEbLimit)

prop_regularBlockWithinLimit :: Property
prop_regularBlockWithinLimit =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        rbSize = bytes (forgeRegularBlockSize sel)
     in counterexample ("regular-block size " <> show rbSize <> " > limit " <> show rbLimit) $
          rbSize <= rbLimit

prop_regularBlockUrgentOnly :: Property
prop_regularBlockUrgentOnly =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
     in all ((== UrgentLane) . laneOf) (forgeRegularBlockTxs sel)

prop_endorserBlockFifoMerged :: Property
prop_endorserBlockFifoMerged =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        ebTicketNos = map txTicketNo (forgeEndorserBlockTxs sel)
     in -- arrival order across both lanes, and the rider count is honest
        sort ebTicketNos == ebTicketNos
          && forgeUrgentInEndorserBlock sel
            == length (filter ((== UrgentLane) . laneOf) (forgeEndorserBlockTxs sel))

prop_expressReserveArithmetic :: Property
prop_expressReserveArithmetic =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        rbTaken = min (fromIntegral nu) rbLimit
        heldBack = min (fromIntegral nu - rbTaken) rbLimit
        overflow = fromIntegral nu - rbTaken - heldBack
        aboard = maybe 0 (min overflow) mayEbLimit
     in counterexample ("overflow=" <> show overflow) $
          null (forgeEndorserBlockTxs sel)
            || fromIntegral (forgeUrgentInEndorserBlock sel) == aboard

prop_blocksAreDisjoint :: Property
prop_blocksAreDisjoint =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        selected = labels (forgeRegularBlockTxs sel) <> labels (forgeEndorserBlockTxs sel)
     in nub selected == selected

-- | Giorgos's min-fill rule: an endorser block is only worth certifying at
-- ≥ half a regular block. Below that the selection is withheld — the txs stay
-- in the lane and the summary reports the held flag (the dashboard's
-- "pooling — below min fill"). Every tx here has size 1, so with rbLimit = 8
-- the threshold is 4 optimistic txs.
endorserBlockWithheldBelowMinFill :: Assertion
endorserBlockWithheldBelowMinFill = do
  let lanes = mkLanes 1 3
      sel = selectForForge (sz 8) (Just (sz 10)) 0 True lanes
  labels (forgeEndorserBlockTxs sel) @?= []
  forgeEndorserBlockHeld sel @?= True
  -- the withheld txs are pooled, not dropped: the lane still reports them waiting
  forgeOptimisticWaiting sel @?= 3

-- | The threshold is inclusive: exactly half a regular block is worth issuing.
endorserBlockIssuesOnMinFill :: Assertion
endorserBlockIssuesOnMinFill = do
  let lanes = mkLanes 1 4
      sel = selectForForge (sz 8) (Just (sz 10)) 0 True lanes
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3", "o4"]
  forgeEndorserBlockHeld sel @?= False

-- | The announcement age escape: after 'ebAgeEscapeRbIntervals' ranking
-- blocks without an EB announcement, a below-threshold endorser block is
-- issued anyway — the trickle stops pooling.
endorserBlockIssuesBelowMinFillOnAgeEscape :: Assertion
endorserBlockIssuesBelowMinFillOnAgeEscape = do
  let lanes = mkLanes 1 3
      sel = selectForForge (sz 8) (Just (sz 10)) ebAgeEscapeRbIntervals True lanes
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3"]
  forgeEndorserBlockHeld sel @?= False

-- | The escape opens the gate; it does not conjure an endorser block from an
-- empty lane.
ageEscapeIssuesNothingFromAnEmptyLane :: Assertion
ageEscapeIssuesNothingFromAnEmptyLane = do
  let lanes = mkLanes 1 0
      sel = selectForForge (sz 8) (Just (sz 10)) ebAgeEscapeRbIntervals True lanes
  labels (forgeEndorserBlockTxs sel) @?= []
  forgeEndorserBlockHeld sel @?= False

-- | Withheld exactly when the selection is worth less than |RB|/2 — and the
-- held flag fires only when something was actually waiting.
prop_minFillWithholding :: Property
prop_minFillWithholding =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        -- unit-size txs: the would-be endorser block carries the urgent
        -- overflow (beyond one block's worth held in reserve) plus the
        -- optimistic lane, capped at the EB limit
        rbTaken = min (fromIntegral nu) rbLimit
        heldBack = min (fromIntegral nu - rbTaken) rbLimit
        urgentOverflow = fromIntegral nu - rbTaken - heldBack
        ebBytes = maybe 0 (min (urgentOverflow + fromIntegral no)) mayEbLimit
        worthIssuing = 2 * ebBytes >= rbLimit
     in counterexample ("ebBytes=" <> show ebBytes <> " rbLimit=" <> show rbLimit) $
          if worthIssuing
            then not (forgeEndorserBlockHeld sel)
            else
              null (forgeEndorserBlockTxs sel)
                && forgeEndorserBlockHeld sel == (ebBytes > 0)

{-------------------------------------------------------------------------------
  summariseForgeSelection
-------------------------------------------------------------------------------}

-- | A pool view for the summary tests: the summary copies it through, the
-- assertions below only read the per-lane counts.
emptyPoolFill :: LanePoolFill
emptyPoolFill =
  LanePoolFill
    { urgentPoolBytes = LaneByteCount 0
    , urgentPoolByteCapacity = LaneByteCount 0
    , urgentPoolSeconds = 0
    , optimisticPoolBytes = LaneByteCount 0
    , optimisticPoolByteCapacity = LaneByteCount 0
    , optimisticPoolSeconds = 0
    }

-- | The summary splits the endorser block into optimistic txs and urgent
-- riders; the regular block stays urgent-only. Five urgent txs against a
-- 2-tx block: two forge now, two are the express reserve, one rides.
summaryCountsUrgentRbOptimisticEb :: Assertion
summaryCountsUrgentRbOptimisticEb = do
  let lanes =
        lanesOf
          [ticket n ("u" <> show n) | n <- [1 .. 5]]
          [ticket 6 "o1", ticket 7 "o2", ticket 8 "o3"]
      summary = summariseForgeSelection emptyPoolFill (selectForForge (sz 2) (Just (sz 10)) 0 True lanes)
  unLaneTxCount (urgentInRegularBlock summary) @?= 2
  unLaneTxCount (urgentInEndorserBlock summary) @?= 1
  unLaneTxCount (optimisticInEndorserBlock summary) @?= 3

prop_summaryMatchesSelection :: Property
prop_summaryMatchesSelection =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) 0 True (mkLanes nu no)
        summary = summariseForgeSelection emptyPoolFill sel
     in unLaneTxCount (urgentInRegularBlock summary) == length (forgeRegularBlockTxs sel)
          && unLaneTxCount (optimisticInEndorserBlock summary)
            + unLaneTxCount (urgentInEndorserBlock summary)
            == length (forgeEndorserBlockTxs sel)

{-------------------------------------------------------------------------------
  Lanes
-------------------------------------------------------------------------------}

capacitiesAreIndependentAndAdditive :: Assertion
capacitiesAreIndependentAndAdditive = do
  let caps = mkLaneCapacities (sz 4, sz 6)
  bytes (laneCapacityFor UrgentLane caps) @?= 4
  bytes (laneCapacityFor OptimisticLane caps) @?= 6
  bytes (totalLaneCapacity caps) @?= 10

-- | Interleaved ticket numbers across lanes; the logical order follows the ticket
-- number, i.e. arrival order, regardless of lane.
logicalOrderIsUrgentThenOptimistic :: Assertion
logicalOrderIsUrgentThenOptimistic = do
  let lanes =
        lanesOf
          [ticket 1 "a", ticket 3 "c"]
          [ticket 2 "b", ticket 4 "d"]
  labels (orderedLaneTickets lanes) @?= ["a", "b", "c", "d"]

-- | The diffusion-time budget is split asymmetrically on purpose: urgent keeps
-- a SHORT window (time-sensitive traffic must not queue for hours) while the
-- patient lane buffers several endorser blocks' worth. A regression to an even
-- or shared split silently reopens the priority inversion measured live: a
-- deep patient backlog starving urgent admission.
timeBudgetSplitsAsymmetrically :: Assertion
timeBudgetSplitsAsymmetrically = do
  laneTimeoutCapacity UrgentLane 16 @?= 4
  laneTimeoutCapacity OptimisticLane 16 @?= 12
  -- nothing is lost or double-counted: the two shares are the whole budget
  laneTimeoutCapacity UrgentLane 16 + laneTimeoutCapacity OptimisticLane 16 @?= 16
