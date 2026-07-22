{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE TypeApplications #-}

-- | The one identity the announced-endorser-block mempool strip
-- ("LeiosMempoolStrip") stands on: the hash the mempool computes for a
-- transaction ('txLeiosHash') is the hash a forged endorser block refers
-- to it by, which is in turn what the download side recomputes from the
-- closure's wire bytes ('hashLeiosTx'). The wire bytes are the
-- transaction's own serialisation — not the mempool's CBOR-in-CBOR
-- envelope — so these three must be pinned against each other.
module Test.Consensus.Cardano.LeiosTxHash (tests) where

import Cardano.Ledger.Api (DijkstraEra, Tx, mkBasicTx, mkBasicTxBody)
import Cardano.Ledger.Core (TopTx)
import Cardano.Protocol.Crypto (StandardCrypto)
import Cardano.Slotting.Slot (SlotNo (..))
import Data.List.NonEmpty (NonEmpty ((:|)))
import LeiosDemoTypes
  ( ForgedLeiosEb (..)
  , LeiosTx (..)
  , forgeLeiosEb
  , hashLeiosTx
  , leiosEbBodyItems
  )
import Ouroboros.Consensus.Ledger.SupportsMempool (GenTx, txFromLeiosBytes, txLeiosHash)
import Ouroboros.Consensus.Protocol.Praos (Praos)
import Ouroboros.Consensus.Shelley.HFEras ()
import Ouroboros.Consensus.Shelley.Ledger (ShelleyBlock)
import Ouroboros.Consensus.Shelley.Ledger.Mempool (mkShelleyTx)
import Test.Tasty
import Test.Tasty.HUnit

tests :: TestTree
tests =
  testGroup
    "LeiosTxHash"
    [ testCase "the mempool, the forged endorser block and the wire agree on a transaction's hash" mempoolForgeAndWireAgree
    ]

type DijkstraBlock = ShelleyBlock (Praos StandardCrypto) DijkstraEra

mempoolForgeAndWireAgree :: Assertion
mempoolForgeAndWireAgree = do
  let tx = mkBasicTx mkBasicTxBody :: Tx TopTx DijkstraEra
      gtx = mkShelleyTx tx :: GenTx DijkstraBlock
      ForgedLeiosEb{body, txClosure} = forgeLeiosEb (SlotNo 7) (tx :| [])
  (bodyHash, closureHash, wireBytes) <-
    case (leiosEbBodyItems body, txClosure) of
      ([(_ix, bodyHash, _size)], [(closureHash, wireBytes)]) ->
        pure (bodyHash, closureHash, wireBytes)
      _ -> assertFailure "one transaction in, one closure entry out"
  -- The forged body and its closure name the transaction identically.
  closureHash @?= bodyHash
  -- The mempool recognises the transaction by exactly that hash.
  txLeiosHash gtx @?= Just bodyHash
  -- The download side, hashing the raw wire bytes, lands on it too.
  hashLeiosTx (MkLeiosTx wireBytes) @?= bodyHash
  -- And the wire bytes decode back to a transaction with that hash — the
  -- inverse a superseded block's readmission stands on.
  (txLeiosHash =<< txFromLeiosBytes @DijkstraBlock wireBytes) @?= Just bodyHash
