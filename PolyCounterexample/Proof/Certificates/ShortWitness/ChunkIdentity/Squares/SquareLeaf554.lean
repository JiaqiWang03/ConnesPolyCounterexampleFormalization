module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf554

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 127 13

def table : RawPoly :=
  [
    ([], ((5898929 : ℚ) / 576000000000000)),
    ([-5, -5, -3, 1], ((-8059 : ℚ) / 288000000000000)),
    ([-5, -4, -3, 1], ((-71573 : ℚ) / 192000000000000)),
    ([-4, -6, -3, 1], ((-12583 : ℚ) / 76800000000000)),
    ([-3, -6, -3, 1], ((-271057 : ℚ) / 1152000000000000)),
    ([-3, -2, -3, 1], ((-49841 : ℚ) / 384000000000000)),
    ([-3, 2, -3, 2], ((-392891 : ℚ) / 288000000000000)),
    ([-2, 3, -2, -2], ((-53649 : ℚ) / 64000000000000)),
    ([-2, 3, -2, 3], ((-392891 : ℚ) / 288000000000000)),
    ([-1, 3, 2, -6], ((-54619 : ℚ) / 192000000000000)),
    ([-1, 3, 2, -1], ((-341923 : ℚ) / 576000000000000)),
    ([-1, 3, 2, 3], ((-49841 : ℚ) / 384000000000000)),
    ([-1, 3, 3, -2], ((-2309 : ℚ) / 9000000000000)),
    ([-1, 3, 4, 5], ((-71573 : ℚ) / 192000000000000)),
    ([-1, 3, 5, -6], ((-152603 : ℚ) / 288000000000000)),
    ([-1, 3, 5, -4], ((-51407 : ℚ) / 288000000000000)),
    ([-1, 3, 5, 5], ((-8059 : ℚ) / 288000000000000)),
    ([-1, 3, 6, -4], ((-13961 : ℚ) / 96000000000000)),
    ([-1, 3, 6, 3], ((-271057 : ℚ) / 1152000000000000)),
    ([-1, 3, 6, 4], ((-12583 : ℚ) / 76800000000000)),
    ([1, -2, -3, 1], ((-341923 : ℚ) / 576000000000000)),
    ([2, -3, -3, 1], ((-2309 : ℚ) / 9000000000000)),
    ([2, 2, -3, 2], ((-53649 : ℚ) / 64000000000000)),
    ([4, -6, -3, 1], ((-13961 : ℚ) / 96000000000000)),
    ([4, -5, -3, 1], ((-51407 : ℚ) / 288000000000000)),
    ([6, -5, -3, 1], ((-152603 : ℚ) / 288000000000000)),
    ([6, -2, -3, 1], ((-54619 : ℚ) / 192000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf554
