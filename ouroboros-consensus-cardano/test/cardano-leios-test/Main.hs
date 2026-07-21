module Main (main) where

import qualified Test.Consensus.Cardano.LeiosTxHash
import Test.Tasty

main :: IO ()
main = defaultMain Test.Consensus.Cardano.LeiosTxHash.tests
