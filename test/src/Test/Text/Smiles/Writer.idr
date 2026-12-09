module Test.Text.Smiles.Writer

import Chem
import Chem.Parity

import Data.Graph.Indexed.Util as GU
import Data.Graph.Indexed.Query.DFS
import Data.Graph.Indexed.Query.Subgraph
import Data.String
import Data.Tree
import Data.Vect

import Derive.Prelude

import Hedgehog

import System.File

import Test.Data.Graph.Generators
import Test.Text.Smiles.Generators

import Text.Molfile.Types
import Text.ParseError
import Text.Smiles.Parser
import Text.Smiles.Types
import Text.Smiles.Writer

%default total
%language ElabReflection

%default total

--------------------------------------------------------------------------------
--          Test data
--------------------------------------------------------------------------------

||| Handselected SMILES strings, from problems occuring during development.
smilesTests : List String
smilesTests =
  [ "CC"
  , "[Cu+2].[O-]S(=O)(=O)[O-]"
  , "C1C(C2C(C3C(C4C(C5C(C6C(C7C(C8C(C9C(C%10C(CC)C%10C)C9C)C8C)C7C)C6C)C5C)C4C)C3C)C2C)C1"
  , "C[S@](=O)c1ccccc1"
  , "CC.CC"
  , "C12CC1C2"
  , "C12CC2C1"
  , "c1ccc(cc1)C(=O)O[C@@H]2C[NH+]3CCC2CC3"
  , "O1C2N[C@H]12"
  , "O1C2N[C@@H]21" -- TODO currently failing
  ]

covering
loadZinc : IO (List String)
loadZinc = do
  Right content <- readFile "resources/zinc.txt"
    | Left err => do
        printLn err
        pure []

  pure (map trim (lines content))

genGraph : Gen (Graph SmilesBond SmilesAtom)
genGraph = lgraph (linear 1 50) (linear 0 80) bond atom

export
smilesRoundtrip : String -> String
smilesRoundtrip s =
  case readSmiles' s of
    Left _        => "Parse error."
    Right (G _ g) => graphToSmiles g

--------------------------------------------------------------------------------
--          Tests
--------------------------------------------------------------------------------

covering
roundtripGraphs : String -> ChemRes [SmilesParseErr] (SmilesGraph, SmilesGraph)
roundtripGraphs s = do
  original  <- readSmiles s
  roundtrip <- readSmiles (smilesRoundtrip s)
  pure (original, roundtrip)

covering
isSameGraph : SmilesGraph -> SmilesGraph -> Bool
isSameGraph (G o1 g1) (G o2 g2) =
  isJust (query (\(SB _ b1), (SB _ b2) => b1 == b2) (==) g1 g2)
  && (o1 == o2)
  && (GU.size g1 == GU.size g2)

covering
testRoundtrip : (Nat, String) -> PropertyT ()
testRoundtrip (n, s) =
  case roundtripGraphs s of
    Left err => do
      footnote """
               Line:             \{show n}
               Failed to parse:  \{s}
               """
      failure

    Right (original@(G _ g1), roundtrip@(G _ g2)) =>
      if isSameGraph original roundtrip
        then success
        else do
          footnote """
                   Line:              \{show n}
                   SMILES original:   \{s}
                   SMILES roundtrip:  \{smilesRoundtrip s}

                   Graph  original:   \{show g1}
                   Graph  roundtrip:  \{show g2}
                   """
          failure

--------------------------------------------------------------------------------
--          Properties
--------------------------------------------------------------------------------

covering
testRoundtrips : List String -> Property
testRoundtrips ls =
  property1 $ traverse_ testRoundtrip (zip [1..(length ls)] ls)

covering
testRoundtripsGen : Property
testRoundtripsGen = property $ do
  G _ g <- forAll genGraph
  testRoundtrip (0, (graphToSmiles g))


covering
testRoundtripsMini : Property
testRoundtripsMini = testRoundtrips smilesTests

-- TODO This succeeds, when zinc.txt is not found.
covering
testRoundtripsZincIO : IO Property
testRoundtripsZincIO = do
  zinc <- loadZinc
  pure (testRoundtrips zinc)

--------------------------------------------------------------------------------
--          parityTests
--------------------------------------------------------------------------------

parameters (n          : Nat)
           {auto 0 prf : IsSucc n}

  genVect : Gen (Vect n Nat)
  genVect = pure (map finToNat (range {len = n}))

  genSwap : Gen (Fin n, Fin n)
  genSwap = MkPair <$> anyFin n <*> anyFin n

  genMultipleSwaps : (nSwaps : Nat) -> Gen (List (Fin n, Fin n))
  genMultipleSwaps nSwaps = Gen.list (linear nSwaps nSwaps) genSwap

swap : (i, j : Fin n) -> Vect n a -> Vect n a
swap i j v =
  case i == j of
    True => v
    _    => replaceAt j (index i v) $ replaceAt i (index j v) v

multipleSwaps : List (Fin n, Fin n) -> Vect n a -> Vect n a
multipleSwaps swaps v = foldl (\acc, (i, j) => swap i j acc) v swaps

countEffectiveSwaps : List (Fin n, Fin n) -> Nat
countEffectiveSwaps = count (\(i,j) => (i /= j))

parityTest : Ord a => List (Fin n, Fin n) -> Vect n a -> Bool
parityTest swaps v =
  let v' = multipleSwaps swaps v
      initial        = parity $ toList v
      final          = parity $ toList v'
      expectedChange = cast $ countEffectiveSwaps swaps
  in initial <+> expectedChange == final

parityTestGen : Property
parityTestGen = property $ do
  n      <- forAll $ Gen.nat $ linear 0 10
  v      <- forAll $ genVect (S n)
  nSwaps <- forAll $ Gen.nat $ linear 0 10
  swaps  <- forAll $ genMultipleSwaps (S n) nSwaps
  case parityTest swaps v of
    True  => success
    False => do
             footnote "Something went wrong"
             failure

--------------------------------------------------------------------------------
--          props
--------------------------------------------------------------------------------

covering
export
propsIO : IO Group
propsIO = do
  zincProp <- testRoundtripsZincIO
  pure $ MkGroup "Text.Smiles.Writer"
    [ ("testRoundtripsMini", testRoundtripsMini)
    , ("testRoundtripsZinc", zincProp)
    , ("testRoundtripsGen",  testRoundtripsGen)
    , ("parityTest",         parityTestGen)
    ]

--------------------------------------------------------------------------------
--          printTree
--------------------------------------------------------------------------------

-- Helpfull to to visualize a smiles graph
-- e.g. in the repl> :exec printSmilesIdxTree "CC(CO)C"
-- TODO replace with printTree from app/src/Prog/Trees.idr
printTree' : Interpolation n => IGraph k e n -> Tree (Fin k) -> IO ()
printTree' g = putStrLn . drawTree. map pretty
  where
    pretty : Fin k -> String
    pretty x = "\{show x}: \{lab g x}"

printSmilesIdxTree : String -> IO ()
printSmilesIdxTree s =
  case readSmiles' s of
       Left e        => putStrLn "An error occured"
       Right (G _ g) => traverse_ (printTree' g) $ dff' g

