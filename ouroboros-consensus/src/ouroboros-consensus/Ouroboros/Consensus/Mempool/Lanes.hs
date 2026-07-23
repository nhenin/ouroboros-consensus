{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}

-- | The dynamic-pricing mempool lanes and the rule that turns them into a block.
--
-- A transaction buys an inclusion strategy (urgent or optimistic) and is kept in
-- the matching lane. This module owns the lane-level policy and nothing else: it
-- intentionally knows nothing about ledger validation, UTxO-HD diffs, Dijkstra
-- transactions, or the mempool's mutable state — those live in the infrastructure
-- modules that drive it.
--
-- The one invariant everything here preserves: the logical ledger order is the
-- whole urgent lane followed by the whole optimistic lane. An optimistic
-- transaction is only ever applied after every urgent one.
module Ouroboros.Consensus.Mempool.Lanes
  ( -- * Lanes
    MempoolLanes (..)
  , emptyMempoolLanes
  , appendMempoolLaneTx
  , mempoolLaneTxSeq
  , laneTickets
  , orderedLaneTickets
  , mempoolLanesFromTicketLane
    -- * Lane capacities
  , LaneCapacities (..)
  , mkLaneCapacities
  , laneCapacityFor
  , laneTimeoutCapacity
  , totalLaneCapacity
    -- * Forge selection
  , ForgeSelection (..)
  , ebAgeEscapeRbIntervals
  , selectForForge
    -- * Forge lane summary
  , LaneTxCount (..)
  , LaneByteCount (..)
  , ForgeLaneSummary (..)
  , LanePoolFill (..)
  , summariseForgeSelection
  , renderForgeLaneSummary
  , renderForgeQueueSummary
  ) where

import Data.Time.Clock (DiffTime)
import qualified Data.Foldable as Foldable
import Data.List (sortOn)
import qualified Data.Set as Set
import Data.Measure (Measure)
import qualified Data.Measure as Measure
import GHC.Generics (Generic)
import NoThunks.Class
import Data.Word (Word32, Word64)
import Ouroboros.Consensus.Ledger.SupportsMempool
  ( ByteSize32 (..)
  , HasByteSize (..)
  , MempoolLane (..)
  )
import Ouroboros.Consensus.Mempool.TxSeq (TxSeq (..), TxTicket (..))
import qualified Ouroboros.Consensus.Mempool.TxSeq as TxSeq

{-------------------------------------------------------------------------------
  Lanes
-------------------------------------------------------------------------------}

-- | The mempool transactions partitioned into the two dynamic-pricing lanes.
--
-- Each lane keeps its transactions in arrival (ticket) order.
data MempoolLanes sz tx = MempoolLanes
  { urgentLaneTxs :: !(TxSeq sz tx)
  -- ^ Transactions that bought the urgent inclusion strategy.
  , optimisticLaneTxs :: !(TxSeq sz tx)
  -- ^ Transactions that bought the optimistic inclusion strategy.
  }
  deriving stock Generic
  deriving anyclass NoThunks

-- | Empty lanes.
emptyMempoolLanes :: Measure sz => MempoolLanes sz tx
emptyMempoolLanes =
  MempoolLanes
    { urgentLaneTxs = TxSeq.Empty
    , optimisticLaneTxs = TxSeq.Empty
    }

-- | Append a transaction to the back of its lane, preserving arrival order.
appendMempoolLaneTx ::
  Measure sz =>
  MempoolLane ->
  TxTicket sz tx ->
  MempoolLanes sz tx ->
  MempoolLanes sz tx
appendMempoolLaneTx lane txTicket mempoolLanes =
  case lane of
    UrgentLane ->
      mempoolLanes{urgentLaneTxs = urgentLaneTxs mempoolLanes :> txTicket}
    OptimisticLane ->
      mempoolLanes{optimisticLaneTxs = optimisticLaneTxs mempoolLanes :> txTicket}

-- | The transaction sequence of a single lane.
mempoolLaneTxSeq ::
  MempoolLane ->
  MempoolLanes sz tx ->
  TxSeq sz tx
mempoolLaneTxSeq = \case
  UrgentLane -> urgentLaneTxs
  OptimisticLane -> optimisticLaneTxs

-- | The tickets of a single lane, in arrival order.
laneTickets ::
  MempoolLane ->
  MempoolLanes sz tx ->
  [TxTicket sz tx]
laneTickets lane =
  TxSeq.toList . mempoolLaneTxSeq lane

-- | All tickets in arrival (ticket-number) order, regardless of lane.
--
-- This is the mempool's externally visible order; the lane split is an internal
-- detail that callers reading the whole mempool should not observe.
orderedLaneTickets ::
  MempoolLanes sz tx ->
  [TxTicket sz tx]
orderedLaneTickets MempoolLanes{urgentLaneTxs, optimisticLaneTxs} =
  sortOn txTicketNo $
    TxSeq.toList urgentLaneTxs <> TxSeq.toList optimisticLaneTxs

-- | Rebuild the lanes from a flat ticket list, classifying each ticket with the
-- given function. Used when revalidating the mempool against a new tip.
mempoolLanesFromTicketLane ::
  Measure sz =>
  (TxTicket sz tx -> MempoolLane) ->
  [TxTicket sz tx] ->
  MempoolLanes sz tx
mempoolLanesFromTicketLane txTicketLane =
  Foldable.foldl'
    (\lanes txTicket -> appendMempoolLaneTx (txTicketLane txTicket) txTicket lanes)
    emptyMempoolLanes

{-------------------------------------------------------------------------------
  Lane capacities
-------------------------------------------------------------------------------}

-- | The admission capacity of each lane.
--
-- The lanes are sized independently so they can be tuned separately (v1 uses
-- @urgent = 2 * RB@ and @optimistic = 2 * EB@).
data LaneCapacities txMeasure = LaneCapacities
  { urgentLaneCapacity :: !txMeasure
  -- ^ Capacity admitted into the urgent lane.
  , optimisticLaneCapacity :: !txMeasure
  -- ^ Capacity admitted into the optimistic lane.
  }
  deriving stock Generic
  deriving anyclass NoThunks

-- | Build 'LaneCapacities' from an @(urgent, optimistic)@ pair.
mkLaneCapacities :: (txMeasure, txMeasure) -> LaneCapacities txMeasure
mkLaneCapacities (urgentLaneCapacity, optimisticLaneCapacity) =
  LaneCapacities{urgentLaneCapacity, optimisticLaneCapacity}

-- | The admission capacity of a single lane.
laneCapacityFor ::
  MempoolLane ->
  LaneCapacities txMeasure ->
  txMeasure
laneCapacityFor = \case
  UrgentLane -> urgentLaneCapacity
  OptimisticLane -> optimisticLaneCapacity

-- | Each lane owns a share of the mempool's diffusion-time budget. The lanes
-- are separate markets end to end: a full patient lane must never block
-- urgent admission (measured live: a deep optimistic backlog starved urgent
-- ingress through the shared budget). The shares are asymmetric on purpose,
-- but less than they used to be: since the lanes' FIFO merge the endorser
-- block drains the urgent pool too, so a two-EB urgent pool needs a time
-- window sized to match — a quarter of the budget keeps the byte cap the
-- binding one, while the patient lane keeps the lion's share for its many
-- endorser blocks' worth of buffered demand.
laneTimeoutCapacity :: MempoolLane -> DiffTime -> DiffTime
laneTimeoutCapacity UrgentLane total = total / 4
laneTimeoutCapacity OptimisticLane total = total * 3 / 4

-- | The combined capacity of both lanes.
totalLaneCapacity ::
  Measure txMeasure =>
  LaneCapacities txMeasure ->
  txMeasure
totalLaneCapacity LaneCapacities{urgentLaneCapacity, optimisticLaneCapacity} =
  urgentLaneCapacity `Measure.plus` optimisticLaneCapacity

{-------------------------------------------------------------------------------
  Forge selection
-------------------------------------------------------------------------------}

-- | The transactions a forge picks for the next block, already split by
-- transport.
--
-- This is the one place the dynamic-pricing lanes (urgent / optimistic) meet the
-- linear-Leios transport (regular block / endorser block).
data ForgeSelection sz tx = ForgeSelection
  { forgeRegularBlockTxs :: ![TxTicket sz tx]
  -- ^ Transactions for the regular block (urgent only).
  , forgeEndorserBlockTxs :: ![TxTicket sz tx]
  -- ^ Transactions for the endorser block: the arrival-order (ticket) merge
  -- of the urgent remainder — what the regular block did not take — and the
  -- optimistic lane (the CIP: endorser blocks are open to both lanes, FIFO
  -- over the canonical queue).
  , forgeUrgentInEndorserBlock :: !Int
  -- ^ How many of 'forgeEndorserBlockTxs' are urgent riders. They settle at
  -- the optimistic quote (the ledger's rb-only premium scope).
  , forgeRegularBlockSize :: !sz
  -- ^ Size consumed by 'forgeRegularBlockTxs'.
  , forgeUrgentWaiting :: !Int
  -- ^ Transactions waiting in the urgent lane at forge time (the whole lane,
  -- before the regular-block size limit is applied) — the lane's queue depth.
  , forgeOptimisticWaiting :: !Int
  -- ^ Transactions waiting in the optimistic lane at forge time — its queue depth.
  , forgeEndorserBlockHeld :: !Bool
  -- ^ True when optimistic transactions were waiting but the endorser block
  -- was withheld because the selection sat below the min-fill threshold
  -- (Giorgos's rule) — they pool for the next round.
  }

-- | Pick the transactions for the next block from the lanes, following the
-- dynamic-pricing forge policy:
--
--   * the regular block takes the urgent lane only (the reservation rule:
--     ranking blocks are urgent-only), up to the RB size limit;
--   * the endorser block, when the era provides one (@mayEbLimit@), takes
--     the arrival-order merge of the urgent REMAINDER and the optimistic
--     lane (the CIP: endorser blocks are open to both lanes, FIFO over the
--     canonical queue), up to the EB size limit. Urgent riders settle at
--     the optimistic quote (the ledger's rb-only premium scope).
--
-- The two blocks are disjoint by construction: the endorser block draws the
-- urgent lane only from what the regular block left behind. An optimistic
-- transaction never lands in the regular block. Without an endorser block
-- the optimistic lane is simply not forged this round.
--
-- An endorser block is only issued when it is worth certifying: at least half
-- a regular block full (Giorgos's min-fill rule, |RB|/2 in bytes). Below that
-- the whole selection is withheld and the transactions pool in the lane for
-- the next round — in the low-traffic case nothing is served later than plain
-- Praos with dynamic pricing would have served it, because the second half of
-- the regular block is the price controller's headroom, not free space.
--
-- One escape (the CIP's announcement age escape): once
-- 'ebAgeEscapeRbIntervals' ranking blocks have passed since the last EB
-- announcement, a below-threshold endorser block may be issued anyway, so a
-- light trickle cannot pool forever. At ordinary load the threshold is
-- crossed naturally and the escape never fires.
selectForForge ::
  (Measure sz, HasByteSize sz) =>
  -- | Regular-block size limit.
  sz ->
  -- | Endorser-block size limit, when the era has one.
  Maybe sz ->
  -- | Ranking blocks since the last EB announcement (the age escape opens
  -- at 'ebAgeEscapeRbIntervals').
  Word64 ->
  -- | Endorser block open to urgent riders (the CIP's FIFO merge). Safe
  -- only with the announced-EB mempool strip running ("LeiosMempoolStrip"):
  -- a rider re-selected by a later ranking block before the certificate
  -- applies would make the certified batch unappliable, and with one EB in
  -- flight that stalls the patient lane for good.
  Bool ->
  MempoolLanes sz tx ->
  ForgeSelection sz tx
selectForForge rbLimit mayEbLimit rbsSinceEbAnnouncement ridersEnabled MempoolLanes{urgentLaneTxs, optimisticLaneTxs} =
  ForgeSelection
    { forgeRegularBlockTxs = urgentRbTickets
    , forgeEndorserBlockTxs = if endorserBlockWorthIssuing then ebTickets else []
    , forgeUrgentInEndorserBlock = if endorserBlockWorthIssuing then ebUrgentCount else 0
    , forgeRegularBlockSize = urgentRbSize
    , forgeUrgentWaiting = length urgentWaiting
    , forgeOptimisticWaiting = length optimisticWaiting
    , forgeEndorserBlockHeld =
        not endorserBlockWorthIssuing && not (null ebTickets)
    }
 where
  urgentWaiting = TxSeq.toList urgentLaneTxs
  optimisticWaiting = TxSeq.toList optimisticLaneTxs

  (urgentRbTickets, urgentRest, urgentRbSize) =
    takeTicketsWithin rbLimit Measure.zero urgentWaiting

  -- The express reserve: one regular block's worth of the urgent remainder
  -- stays OUT of the endorser block, so the next ranking block is never
  -- empty while urgent traffic waits. The reserve is the NEWEST slice of
  -- the remainder, never the oldest: tickets are per-node arrival order,
  -- so a withheld OLD transaction may be the parent of a rider already in
  -- the endorser block — and the certificate would apply children whose
  -- parent no later block is guaranteed to carry (seen live: an invalid
  -- certificate block, a wedged chain). Holding the newest keeps the
  -- endorser block a dependency-closed prefix: every parent of a rider is
  -- on chain, in this ranking block, or earlier in the same endorser
  -- block. (A selection-policy choice, not a ledger rule: the simulator's
  -- recommended construction merges the whole remainder — flagged for
  -- review.)
  (_urgentHeldForNextBlock, overflowNewestFirst, _reserveSize) =
    takeTicketsWithin rbLimit Measure.zero (reverse urgentRest)
  urgentOverflow = reverse overflowNewestFirst

  -- True arrival order across both lanes: tickets come from one global
  -- counter, and both inputs are ticket-ascending, so the sort is a cheap
  -- two-run merge.
  ebCandidates
    | ridersEnabled = sortOn txTicketNo (urgentOverflow <> optimisticWaiting)
    | otherwise = optimisticWaiting

  (ebTickets, ebSize) =
    case mayEbLimit of
      Nothing -> ([], Measure.zero)
      Just ebLimit ->
        let (taken, _rest, size) =
              takeTicketsWithin ebLimit Measure.zero ebCandidates
         in (taken, size)

  urgentRestTicketNos = Set.fromList (map txTicketNo urgentOverflow)
  ebUrgentCount =
    length (filter ((`Set.member` urgentRestTicketNos) . txTicketNo) ebTickets)

  endorserBlockWorthIssuing = meetsMinFill || ageEscapeOpen

  meetsMinFill =
    2 * unByteSize32 (txMeasureByteSize ebSize)
      >= unByteSize32 (txMeasureByteSize rbLimit)

  ageEscapeOpen = rbsSinceEbAnnouncement >= ebAgeEscapeRbIntervals

-- | The announcement age escape (the CIP's @K@): an endorser block may be
-- issued below the min-fill threshold once this many ranking blocks have
-- passed since the last EB announcement. Bounds the standard lane's batching
-- wait without reopening the thin-certificate pathology: below-threshold
-- certificates are structurally limited to one per @K@ intervals.
ebAgeEscapeRbIntervals :: Word64
ebAgeEscapeRbIntervals = 10

-- | Take the longest ticket prefix whose cumulative size, starting from @start@,
-- stays within @limit@. Returns the taken prefix, the remaining tickets, and the
-- size consumed (including @start@).
takeTicketsWithin ::
  Measure sz =>
  -- | Size limit.
  sz ->
  -- | Size already consumed before this prefix.
  sz ->
  [TxTicket sz tx] ->
  ([TxTicket sz tx], [TxTicket sz tx], sz)
takeTicketsWithin limit start =
  go start []
 where
  go acc selectedTickets = \case
    [] ->
      (reverse selectedTickets, [], acc)
    txTicket : txTickets
      | let acc' = acc `Measure.plus` txTicketSize txTicket
      , acc' Measure.<= limit ->
          go acc' (txTicket : selectedTickets) txTickets
      | otherwise ->
          (reverse selectedTickets, txTicket : txTickets, acc)

{-------------------------------------------------------------------------------
  Forge lane summary
-------------------------------------------------------------------------------}

-- | Where each lane stands against its admission capacity — the pool view.
--
-- A lane admits up to a byte capacity AND up to a diffusion-time budget;
-- whichever fills first is what holds the senders back (pull-based
-- backpressure). Digested by the caller: the time dimension is concrete only
-- where the mempool's measure type is.
data LanePoolFill = LanePoolFill
  { urgentPoolBytes :: !LaneByteCount
  -- ^ Bytes the urgent lane holds right now.
  , urgentPoolByteCapacity :: !LaneByteCount
  -- ^ The urgent lane's admission byte capacity.
  , urgentPoolSeconds :: !Double
  -- ^ Diffusion-time (seconds) the urgent lane holds right now.
  , optimisticPoolBytes :: !LaneByteCount
  , optimisticPoolByteCapacity :: !LaneByteCount
  , optimisticPoolSeconds :: !Double
  }
  deriving stock (Eq, Show, Generic)
  deriving anyclass NoThunks

-- | A transaction count within one lane of one block.
newtype LaneTxCount = LaneTxCount {unLaneTxCount :: Int}
  deriving stock (Eq, Show, Generic)
  deriving anyclass NoThunks

-- | Bytes a lane's transactions occupy in their block — the block's true
-- fullness, since capacity is a byte budget, not a transaction count.
newtype LaneByteCount = LaneByteCount {unLaneByteCount :: Word32}
  deriving stock (Eq, Ord, Show, Generic)
  deriving anyclass NoThunks

-- | The by-lane composition of a forged block pair, for observability.
--
-- 'selectForForge' maps each lane to one block; this reports the result so an
-- operator can see the policy at work: urgent fills the regular block, optimistic
-- fills the endorser block.
--
-- It is derived on demand, never stored: the mempool keeps no lane summary.
data ForgeLaneSummary = ForgeLaneSummary
  { urgentInRegularBlock :: !LaneTxCount
  -- ^ Urgent txs in the regular block (the regular block is urgent-only).
  , optimisticInEndorserBlock :: !LaneTxCount
  -- ^ Optimistic txs carried by the endorser block.
  , urgentInEndorserBlock :: !LaneTxCount
  -- ^ Urgent riders carried by the endorser block — the urgent remainder
  -- the regular block did not take, settling at the optimistic quote.
  , urgentBytesInRegularBlock :: !LaneByteCount
  -- ^ Bytes the urgent txs occupy in the regular block. Capacity is a byte
  -- budget, so this — not the tx count — is the block's true fullness.
  , optimisticBytesInEndorserBlock :: !LaneByteCount
  -- ^ Bytes the WHOLE endorser block occupies — riders included: the
  -- block's true physical fullness, not a per-lane split.
  , urgentWaiting :: !LaneTxCount
  -- ^ Urgent txs still waiting in the lane at forge time (the queue depth).
  , optimisticWaiting :: !LaneTxCount
  -- ^ Optimistic txs still waiting in the lane at forge time (the queue depth).
  , endorserBlockHeld :: !Bool
  -- ^ The endorser block was withheld this round (below min fill).
  , poolFill :: !LanePoolFill
  -- ^ Where each lane stands against its admission capacities.
  }
  deriving stock (Eq, Show, Generic)
  deriving anyclass NoThunks

-- | Summarise a forge selection by lane.
--
-- The regular block is single-lane by policy (urgent only). The endorser
-- block is a FIFO merge: its total splits into optimistic transactions and
-- urgent riders. The waiting counts are the whole lane at forge time
-- (queue depth).
summariseForgeSelection ::
  HasByteSize sz =>
  LanePoolFill ->
  ForgeSelection sz tx ->
  ForgeLaneSummary
summariseForgeSelection
  fill
  ForgeSelection
    { forgeRegularBlockTxs
    , forgeEndorserBlockTxs
    , forgeUrgentInEndorserBlock
    , forgeUrgentWaiting
    , forgeOptimisticWaiting
    , forgeEndorserBlockHeld
    } =
    ForgeLaneSummary
      { urgentInRegularBlock = LaneTxCount (length forgeRegularBlockTxs)
      , optimisticInEndorserBlock =
          LaneTxCount (length forgeEndorserBlockTxs - forgeUrgentInEndorserBlock)
      , urgentInEndorserBlock = LaneTxCount forgeUrgentInEndorserBlock
      , urgentBytesInRegularBlock = ticketBytes forgeRegularBlockTxs
      , optimisticBytesInEndorserBlock = ticketBytes forgeEndorserBlockTxs
      , urgentWaiting = LaneTxCount forgeUrgentWaiting
      , optimisticWaiting = LaneTxCount forgeOptimisticWaiting
      , endorserBlockHeld = forgeEndorserBlockHeld
      , poolFill = fill
      }
 where
  ticketBytes =
    LaneByteCount
      . Foldable.foldl'
        (\acc ticket -> acc + unByteSize32 (txMeasureByteSize (txTicketSize ticket)))
        0

-- | A compact one-line rendering of a 'ForgeLaneSummary' for trace output.
renderForgeLaneSummary :: ForgeLaneSummary -> String
renderForgeLaneSummary summary =
  "forge lanes: RB urgent="
    <> show (unLaneTxCount (urgentInRegularBlock summary))
    <> ", EB optimistic="
    <> show (unLaneTxCount (optimisticInEndorserBlock summary))
    <> ", rbBytes="
    <> show (unLaneByteCount (urgentBytesInRegularBlock summary))
    <> ", ebBytes="
    <> show (unLaneByteCount (optimisticBytesInEndorserBlock summary))
    <> ", ebHeld="
    <> (if endorserBlockHeld summary then "true" else "false")
    <> ", EB urgent="
    <> show (unLaneTxCount (urgentInEndorserBlock summary))

-- | A compact one-line rendering of the per-lane queue depth at forge time.
renderForgeQueueSummary :: ForgeLaneSummary -> String
renderForgeQueueSummary summary =
  "forge queue: urgent="
    <> show (unLaneTxCount (urgentWaiting summary))
    <> ", optimistic="
    <> show (unLaneTxCount (optimisticWaiting summary))
    <> ", quBytes="
    <> show (unLaneByteCount (urgentPoolBytes fill))
    <> ", quCap="
    <> show (unLaneByteCount (urgentPoolByteCapacity fill))
    <> ", quSecs="
    <> show (urgentPoolSeconds fill)
    <> ", qoBytes="
    <> show (unLaneByteCount (optimisticPoolBytes fill))
    <> ", qoCap="
    <> show (unLaneByteCount (optimisticPoolByteCapacity fill))
    <> ", qoSecs="
    <> show (optimisticPoolSeconds fill)
 where
  fill = poolFill summary
