{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingVia #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}

-- | Mempool capacity, size and transaction size datatypes.
--
-- This module also defines how to manually override the mempool capacity.
--
-- > import           Ouroboros.Consensus.Mempool.Capacity (Capacity)
-- > import qualified Ouroboros.Consensus.Mempool.Capacity as Capacity
module Ouroboros.Consensus.Mempool.Capacity
  ( -- * Mempool capacity
    MempoolCapacityBytesOverride (..)
  , computeMempoolCapacity
  , computeMempoolLaneCapacities
  , mkCapacityBytesOverride

    -- * Mempool Size
  , MempoolSize (..)
  ) where

import Data.DerivingVia (InstantiatedAt (..))
import Data.Measure (Measure)
import qualified Data.Measure as Measure
import Data.Semigroup (stimes)
import Data.Word (Word32)
import GHC.Generics
import NoThunks.Class
import Ouroboros.Consensus.Ledger.Basics
import Ouroboros.Consensus.Ledger.SupportsMempool

{-------------------------------------------------------------------------------
  Mempool capacity in bytes
-------------------------------------------------------------------------------}

-- | An override for the default 'MempoolCapacityBytes' which is 2x the
-- maximum transaction capacity
data MempoolCapacityBytesOverride
  = -- | Use 2x the maximum transaction capacity of a block. This will change
    -- dynamically with the protocol parameters adopted in the current ledger.
    NoMempoolCapacityBytesOverride
  | -- | Use the least multiple of the block capacity that is no less than this
    -- size.
    MempoolCapacityBytesOverride !ByteSize32
  deriving (Eq, Show)

-- | Create an override for the mempool capacity using the provided number of
-- bytes.
mkCapacityBytesOverride :: ByteSize32 -> MempoolCapacityBytesOverride
mkCapacityBytesOverride = MempoolCapacityBytesOverride

-- | If no override is provided, calculate the default mempool capacity as 2x
-- the current ledger's maximum transaction capacity of a block.
--
-- If an override is present, reinterpret it as a number of blocks (rounded
-- up), and then simply multiply the ledger's capacity by that number.
computeMempoolCapacity ::
  LedgerSupportsMempool blk =>
  LedgerConfig blk ->
  TickedLedgerState blk mk ->
  MempoolCapacityBytesOverride ->
  TxMeasure blk
computeMempoolCapacity cfg st override =
  computeMempoolCapacityFromTxMeasure (blockCapacityTxMeasure cfg st) override

-- | Compute the capacity of the urgent and optimistic mempool lanes.
--
-- The urgent lane tracks transactions eligible for regular blocks; the
-- optimistic lane tracks transactions eligible for Leios endorser blocks.
computeMempoolLaneCapacities ::
  LedgerSupportsMempool blk =>
  LedgerConfig blk ->
  TickedLedgerState blk mk ->
  MempoolCapacityBytesOverride ->
  (TxMeasure blk, TxMeasure blk)
computeMempoolLaneCapacities cfg st override =
  ( urgentCapacity
  , optimisticCapacity
  )
 where
  -- The lanes buffer for different promises, so their pools are sized
  -- independently. The urgent pool holds about ten demo endorser-block
  -- budgets: urgent overflow can ride in an EB, so this matches ten rounds of
  -- effective service rather than hundreds of the much smaller ranking blocks.
  -- The capacity override (the operator's knob) sizes only the patient pool;
  -- the demo config sets that lane to the same 30 MB admission budget.
  urgentCapacity =
    stimesMeasure urgentPoolRounds (blockCapacityTxMeasure cfg st)

  optimisticCapacity =
    case ebCapacityTxMeasure cfg st of
      Nothing -> Measure.zero
      Just ebCapacity ->
        computeMempoolCapacityFromTxMeasure
          ebCapacity
          override

-- | How many effective regular-block transaction budgets make at least 30 MB.
-- On this devnet the post-overhead budget is 89,088 B, so 337 rounds yield
-- 30,022,656 B, matching ten 3 MB service rounds.
urgentPoolRounds :: Word32
urgentPoolRounds = 337

stimesMeasure :: Measure txMeasure => Word32 -> txMeasure -> txMeasure
stimesMeasure count one =
  capacity
 where
  SemigroupViaMeasure capacity =
    stimes count (SemigroupViaMeasure one)

computeMempoolCapacityFromTxMeasure ::
  (Measure txMeasure, HasByteSize txMeasure) =>
  txMeasure ->
  MempoolCapacityBytesOverride ->
  txMeasure
computeMempoolCapacityFromTxMeasure oneBlock override =
  capacity
 where
  ByteSize32 oneBlockBytes = txMeasureByteSize oneBlock

  blockCount = case override of
    NoMempoolCapacityBytesOverride -> 2
    MempoolCapacityBytesOverride (ByteSize32 x) ->
      -- This calculation is happening at Word32. If it was to overflow, it
      -- will round down instead.
      max 1 $
        if x + oneBlockBytes < x
          then x `div` oneBlockBytes
          else (x + oneBlockBytes - 1) `div` oneBlockBytes

  SemigroupViaMeasure capacity =
    stimes blockCount (SemigroupViaMeasure oneBlock)

newtype SemigroupViaMeasure a = SemigroupViaMeasure a
  deriving newtype (Eq, Measure)
  deriving Semigroup via (InstantiatedAt Measure (SemigroupViaMeasure a))

{-------------------------------------------------------------------------------
  Mempool size
-------------------------------------------------------------------------------}

-- | The size of a mempool.
data MempoolSize = MempoolSize
  { msNumTxs :: !Word32
  -- ^ The number of transactions in the mempool.
  , msNumBytes :: !ByteSize32
  -- ^ The summed byte size of all the transactions in the mempool.
  }
  deriving (Eq, Show, Generic, NoThunks)

instance Semigroup MempoolSize where
  MempoolSize xt xb <> MempoolSize yt yb = MempoolSize (xt + yt) (xb <> yb)

instance Monoid MempoolSize where
  mempty = MempoolSize{msNumTxs = 0, msNumBytes = ByteSize32 0}
  mappend = (<>)
