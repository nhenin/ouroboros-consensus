{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DerivingStrategies #-}

-- | The hash by which Leios endorser blocks refer to transactions.
--
-- Lives in its own leaf module so that
-- 'Ouroboros.Consensus.Ledger.SupportsMempool' can name the type without
-- importing "LeiosDemoTypes" (which itself imports the mempool interface).
module LeiosDemoTxHash (module LeiosDemoTxHash) where

import Control.DeepSeq (NFData)
import Data.ByteString (ByteString)
import qualified Data.ByteString.Base16 as BS16
import qualified Data.ByteString.Char8 as BS8
import GHC.Generics (Generic)
import NoThunks.Class (NoThunks)

newtype TxHash = MkTxHash ByteString
  deriving stock (Eq, Ord, Generic)
  deriving anyclass (NFData, NoThunks)

instance Show TxHash where
  show = prettyTxHash

prettyTxHash :: TxHash -> String
prettyTxHash (MkTxHash bytes) = BS8.unpack (BS16.encode bytes)
