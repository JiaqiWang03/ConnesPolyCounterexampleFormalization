module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf571

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 37 13

def table : RawPoly :=
  [
    ([], ((1800623 : ℚ) / 115200000000000)),
    ([-6, -6, -1, -4], ((-220427 : ℚ) / 576000000000000)),
    ([-6, -2, -1, -2], ((-2939 : ℚ) / 4608000000000)),
    ([-5, -3, -1, -2], ((-4533 : ℚ) / 8000000000000)),
    ([-4, -6, -1, -4], ((-1194919 : ℚ) / 576000000000000)),
    ([-4, -3, -1, -4], ((-623191 : ℚ) / 576000000000000)),
    ([-3, -6, 1, 1], ((-50321 : ℚ) / 576000000000000)),
    ([-2, -3, -1, -3], ((-114413 : ℚ) / 288000000000000)),
    ([-1, -4, -1, -3], ((-58081 : ℚ) / 192000000000000)),
    ([-1, -1, 6, 3], ((-50321 : ℚ) / 576000000000000)),
    ([1, -3, -1, -3], ((-206729 : ℚ) / 288000000000000)),
    ([2, 1, 2, 6], ((-2939 : ℚ) / 4608000000000)),
    ([2, 1, 3, 5], ((-4533 : ℚ) / 8000000000000)),
    ([3, 1, 2, -5], ((-106157 : ℚ) / 576000000000000)),
    ([3, 1, 3, -5], ((-5681 : ℚ) / 36000000000000)),
    ([3, 1, 3, -1], ((-206729 : ℚ) / 288000000000000)),
    ([3, 1, 3, 2], ((-114413 : ℚ) / 288000000000000)),
    ([3, 1, 4, 1], ((-58081 : ℚ) / 192000000000000)),
    ([4, 1, 3, 4], ((-623191 : ℚ) / 576000000000000)),
    ([4, 1, 4, -6], ((-49039 : ℚ) / 1152000000000000)),
    ([4, 1, 6, -5], ((-680849 : ℚ) / 576000000000000)),
    ([4, 1, 6, 4], ((-1194919 : ℚ) / 576000000000000)),
    ([4, 1, 6, 6], ((-220427 : ℚ) / 576000000000000)),
    ([5, -6, -1, -4], ((-680849 : ℚ) / 576000000000000)),
    ([5, -3, -1, -3], ((-5681 : ℚ) / 36000000000000)),
    ([5, -2, -1, -3], ((-106157 : ℚ) / 576000000000000)),
    ([6, -4, -1, -4], ((-49039 : ℚ) / 1152000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf571
