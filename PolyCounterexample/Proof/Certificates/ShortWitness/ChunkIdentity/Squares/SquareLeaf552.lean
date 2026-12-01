module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf552

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 114 13

def table : RawPoly :=
  [
    ([], ((1271477 : ℚ) / 115200000000000)),
    ([-6, -1, -3, -1], ((-245261 : ℚ) / 576000000000000)),
    ([-5, -2, -3, -1], ((-17831 : ℚ) / 576000000000000)),
    ([-5, -2, 6, -4], ((-301 : ℚ) / 768000000000)),
    ([-5, 1, -3, 1], ((-875189 : ℚ) / 1152000000000000)),
    ([-2, -6, -3, -1], ((-9713 : ℚ) / 192000000000000)),
    ([-2, -3, -3, -1], ((-6527 : ℚ) / 288000000000000)),
    ([-2, -3, 6, -4], ((-188329 : ℚ) / 576000000000000)),
    ([-1, -5, -3, -1], ((-17277 : ℚ) / 32000000000000)),
    ([-1, -3, -3, -1], ((-6463 : ℚ) / 28800000000000)),
    ([-1, 3, -1, -6], ((-649961 : ℚ) / 1152000000000000)),
    ([-1, 3, -1, -4], ((-167489 : ℚ) / 230400000000000)),
    ([-1, 3, -1, 5], ((-875189 : ℚ) / 1152000000000000)),
    ([1, 3, 1, -6], ((-205367 : ℚ) / 576000000000000)),
    ([1, 3, 1, -2], ((-6367 : ℚ) / 115200000000000)),
    ([1, 3, 1, 6], ((-245261 : ℚ) / 576000000000000)),
    ([1, 3, 2, 5], ((-17831 : ℚ) / 576000000000000)),
    ([1, 3, 3, 1], ((-6463 : ℚ) / 28800000000000)),
    ([1, 3, 3, 2], ((-6527 : ℚ) / 288000000000000)),
    ([1, 3, 5, -6], ((-485581 : ℚ) / 576000000000000)),
    ([1, 3, 5, 1], ((-17277 : ℚ) / 32000000000000)),
    ([1, 3, 6, -4], ((-6389 : ℚ) / 32000000000000)),
    ([1, 3, 6, 2], ((-9713 : ℚ) / 192000000000000)),
    ([2, -1, -3, -1], ((-6367 : ℚ) / 115200000000000)),
    ([4, -6, -3, -1], ((-6389 : ℚ) / 32000000000000)),
    ([4, -6, 2, 5], ((-301 : ℚ) / 768000000000)),
    ([4, -6, 3, 2], ((-188329 : ℚ) / 576000000000000)),
    ([4, 1, -3, 1], ((-167489 : ℚ) / 230400000000000)),
    ([6, -5, -3, -1], ((-485581 : ℚ) / 576000000000000)),
    ([6, -1, -3, -1], ((-205367 : ℚ) / 576000000000000)),
    ([6, 1, -3, 1], ((-649961 : ℚ) / 1152000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf552
