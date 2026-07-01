-- | Pure tests for the two-lane forge-selection policy
-- ('Ouroboros.Consensus.Mempool.Lanes').
--
-- These pin down the v1 dynamic-pricing lane rules with no ledger, UTxO-HD, or
-- devnet machinery: concrete example cases for readability, plus QuickCheck
-- properties for the invariants that must hold over any lane configuration.
module Test.Consensus.Mempool.Lanes (tests) where

import Data.List (nub)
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
        , testCase "endorser block takes optimistic up to its size limit" endorserBlockTakesOptimisticWithinLimit
        , testCase "endorser block is empty when the era has no EB capacity" endorserBlockIsEmptyWithoutCapacity
        , testProperty "regular block never exceeds its size limit" prop_regularBlockWithinLimit
        , testProperty "regular block is always urgent-only" prop_regularBlockUrgentOnly
        , testProperty "endorser block is always optimistic-only" prop_endorserBlockOptimisticOnly
        , testProperty "no transaction is selected into both blocks" prop_blocksAreDisjoint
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

-- | Each lane maps to one block: the regular block carries the urgent lane, the
-- endorser block the optimistic lane. No optimistic tx fills the regular block,
-- even when it has spare room.
regularBlockUrgentEndorserOptimistic :: Assertion
regularBlockUrgentEndorserOptimistic = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2"]
          [ticket 3 "o1", ticket 4 "o2", ticket 5 "o3"]
      sel = selectForForge (sz 4) (Just (sz 10)) lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1", "u2"]
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3"]
  bytes (forgeRegularBlockSize sel) @?= 2

-- | The regular block takes the urgent prefix that fits the RB limit; the rest of
-- the urgent lane waits (urgent is RB-only, never spilled to the EB).
regularBlockTakesUrgentWithinLimit :: Assertion
regularBlockTakesUrgentWithinLimit = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2", ticket 3 "u3"]
          [ticket 4 "o1", ticket 5 "o2"]
      sel = selectForForge (sz 2) (Just (sz 10)) lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1", "u2"]
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2"]

-- | The endorser block takes the optimistic prefix that fits the EB limit.
endorserBlockTakesOptimisticWithinLimit :: Assertion
endorserBlockTakesOptimisticWithinLimit = do
  let lanes =
        lanesOf
          [ticket 1 "u1"]
          [ticket 2 "o1", ticket 3 "o2", ticket 4 "o3", ticket 5 "o4"]
      sel = selectForForge (sz 1) (Just (sz 3)) lanes
  labels (forgeRegularBlockTxs sel) @?= ["u1"]
  labels (forgeEndorserBlockTxs sel) @?= ["o1", "o2", "o3"]

-- | Without an endorser block the optimistic lane is not forged at all — it no
-- longer fills the regular block.
endorserBlockIsEmptyWithoutCapacity :: Assertion
endorserBlockIsEmptyWithoutCapacity = do
  let lanes = lanesOf [ticket 1 "u1"] [ticket 2 "o1", ticket 3 "o2"]
      sel = selectForForge (sz 10) Nothing lanes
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
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) (mkLanes nu no)
        rbSize = bytes (forgeRegularBlockSize sel)
     in counterexample ("regular-block size " <> show rbSize <> " > limit " <> show rbLimit) $
          rbSize <= rbLimit

prop_regularBlockUrgentOnly :: Property
prop_regularBlockUrgentOnly =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) (mkLanes nu no)
     in all ((== UrgentLane) . laneOf) (forgeRegularBlockTxs sel)

prop_endorserBlockOptimisticOnly :: Property
prop_endorserBlockOptimisticOnly =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) (mkLanes nu no)
     in all ((== OptimisticLane) . laneOf) (forgeEndorserBlockTxs sel)

prop_blocksAreDisjoint :: Property
prop_blocksAreDisjoint =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) (mkLanes nu no)
        selected = labels (forgeRegularBlockTxs sel) <> labels (forgeEndorserBlockTxs sel)
     in nub selected == selected

{-------------------------------------------------------------------------------
  summariseForgeSelection
-------------------------------------------------------------------------------}

-- | The regular block is urgent-only and the endorser block optimistic-only, so
-- the summary just counts each block.
summaryCountsUrgentRbOptimisticEb :: Assertion
summaryCountsUrgentRbOptimisticEb = do
  let lanes =
        lanesOf
          [ticket 1 "u1", ticket 2 "u2"]
          [ticket 3 "o1", ticket 4 "o2", ticket 5 "o3"]
      summary = summariseForgeSelection (selectForForge (sz 4) (Just (sz 10)) lanes)
  unLaneTxCount (urgentInRegularBlock summary) @?= 2
  unLaneTxCount (optimisticInEndorserBlock summary) @?= 3

prop_summaryMatchesSelection :: Property
prop_summaryMatchesSelection =
  forAll genScenario $ \(nu, no, rbLimit, mayEbLimit) ->
    let sel = selectForForge (sz rbLimit) (sz <$> mayEbLimit) (mkLanes nu no)
        summary = summariseForgeSelection sel
     in unLaneTxCount (urgentInRegularBlock summary) == length (forgeRegularBlockTxs sel)
          && unLaneTxCount (optimisticInEndorserBlock summary) == length (forgeEndorserBlockTxs sel)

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
