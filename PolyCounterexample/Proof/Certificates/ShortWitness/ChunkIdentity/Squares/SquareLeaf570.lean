module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf570

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 25 12

def table : RawPoly :=
  [
    ([], ((990979 : ℚ) / 72000000000000)),
    ([-6, -4, -1, -5], ((-418747 : ℚ) / 576000000000000)),
    ([-5, -5, -1, -5], ((-25943 : ℚ) / 28800000000000)),
    ([-5, -4, -1, -5], ((-55409 : ℚ) / 64000000000000)),
    ([-4, -6, -1, -5], ((-83399 : ℚ) / 96000000000000)),
    ([-4, -3, -1, -5], ((-445841 : ℚ) / 1152000000000000)),
    ([-3, -6, -1, -5], ((-4151 : ℚ) / 144000000000000)),
    ([-2, -3, -1, -5], ((-115561 : ℚ) / 96000000000000)),
    ([-1, -1, -1, -4], ((-5497 : ℚ) / 32000000000000)),
    ([2, -3, -1, -5], ((-1637 : ℚ) / 32000000000000)),
    ([2, -3, 6, -4], ((-192059 : ℚ) / 230400000000000)),
    ([3, -6, -1, -5], ((-74501 : ℚ) / 96000000000000)),
    ([4, -6, 3, -2], ((-192059 : ℚ) / 230400000000000)),
    ([4, -5, -1, -5], ((-6463 : ℚ) / 96000000000000)),
    ([4, 1, 1, 1], ((-5497 : ℚ) / 32000000000000)),
    ([5, 1, 3, -2], ((-1637 : ℚ) / 32000000000000)),
    ([5, 1, 3, 2], ((-115561 : ℚ) / 96000000000000)),
    ([5, 1, 3, 4], ((-445841 : ℚ) / 1152000000000000)),
    ([5, 1, 4, 5], ((-55409 : ℚ) / 64000000000000)),
    ([5, 1, 4, 6], ((-418747 : ℚ) / 576000000000000)),
    ([5, 1, 5, -4], ((-6463 : ℚ) / 96000000000000)),
    ([5, 1, 5, 5], ((-25943 : ℚ) / 28800000000000)),
    ([5, 1, 6, -3], ((-74501 : ℚ) / 96000000000000)),
    ([5, 1, 6, 3], ((-4151 : ℚ) / 144000000000000)),
    ([5, 1, 6, 4], ((-83399 : ℚ) / 96000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf570
