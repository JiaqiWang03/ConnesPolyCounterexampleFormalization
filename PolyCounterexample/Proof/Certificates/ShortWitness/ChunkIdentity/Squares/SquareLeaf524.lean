module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf524

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 140 13

def table : RawPoly :=
  [
    ([], ((323749 : ℚ) / 28800000000000)),
    ([-6, -3, -6, 4], ((-49039 : ℚ) / 1152000000000000)),
    ([-6, -3, 2, -5], ((-100639 : ℚ) / 384000000000000)),
    ([-5, -4, -5, -6], ((-37129 : ℚ) / 96000000000000)),
    ([-5, -2, -6, 4], ((-3349 : ℚ) / 23040000000000)),
    ([-5, -2, 6, -2], ((-7877 : ℚ) / 288000000000000)),
    ([-4, -2, -5, -6], ((-96539 : ℚ) / 192000000000000)),
    ([-4, 6, -2, 3], ((-14531 : ℚ) / 24000000000000)),
    ([-4, 6, 2, -5], ((-25757 : ℚ) / 57600000000000)),
    ([-4, 6, 2, 3], ((-20561 : ℚ) / 192000000000000)),
    ([-4, 6, 2, 5], ((-3349 : ℚ) / 23040000000000)),
    ([-4, 6, 3, 2], ((-633127 : ℚ) / 576000000000000)),
    ([-4, 6, 3, 6], ((-49039 : ℚ) / 1152000000000000)),
    ([-4, 6, 6, -2], ((-6527 : ℚ) / 96000000000000)),
    ([-3, -6, -5, -6], ((-32539 : ℚ) / 288000000000000)),
    ([-3, -2, -6, 4], ((-20561 : ℚ) / 192000000000000)),
    ([-3, 2, -6, 4], ((-14531 : ℚ) / 24000000000000)),
    ([-3, 2, -5, -6], ((-22447 : ℚ) / 96000000000000)),
    ([-2, -3, -6, 4], ((-633127 : ℚ) / 576000000000000)),
    ([2, -6, -6, 4], ((-6527 : ℚ) / 96000000000000)),
    ([2, -6, 2, 5], ((-7877 : ℚ) / 288000000000000)),
    ([4, -6, -5, -6], ((-288503 : ℚ) / 288000000000000)),
    ([4, -6, -5, -4], ((-3701 : ℚ) / 6400000000000)),
    ([4, 5, 6, -4], ((-3701 : ℚ) / 6400000000000)),
    ([5, -2, -6, 4], ((-25757 : ℚ) / 57600000000000)),
    ([5, -2, 3, 6], ((-100639 : ℚ) / 384000000000000)),
    ([6, 5, -2, 3], ((-22447 : ℚ) / 96000000000000)),
    ([6, 5, 2, 4], ((-96539 : ℚ) / 192000000000000)),
    ([6, 5, 4, 5], ((-37129 : ℚ) / 96000000000000)),
    ([6, 5, 6, -4], ((-288503 : ℚ) / 288000000000000)),
    ([6, 5, 6, 3], ((-32539 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf524
