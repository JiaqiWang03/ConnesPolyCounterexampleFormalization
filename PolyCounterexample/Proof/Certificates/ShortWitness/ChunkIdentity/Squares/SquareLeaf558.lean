module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf558

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 153 12

def table : RawPoly :=
  [
    ([], ((803653 : ℚ) / 64000000000000)),
    ([-6, -5, -2, -6], ((-216013 : ℚ) / 288000000000000)),
    ([-6, -5, 2, -5], ((-4997 : ℚ) / 16000000000000)),
    ([-6, 3, 1, -6], ((-610547 : ℚ) / 576000000000000)),
    ([-6, 3, 1, 4], ((-6467 : ℚ) / 28800000000000)),
    ([-6, 3, 3, -1], ((-118519 : ℚ) / 576000000000000)),
    ([-5, -5, -2, -6], ((-8707 : ℚ) / 72000000000000)),
    ([-5, -2, -2, -6], ((-3439 : ℚ) / 12800000000000)),
    ([-5, 2, 2, -6], ((-24723 : ℚ) / 64000000000000)),
    ([-4, -5, -2, -6], ((-21571 : ℚ) / 14400000000000)),
    ([-4, -4, -2, -6], ((-62257 : ℚ) / 192000000000000)),
    ([-4, -1, -3, 6], ((-6467 : ℚ) / 28800000000000)),
    ([-2, -6, -2, -6], ((-15343 : ℚ) / 28800000000000)),
    ([1, -3, -3, 6], ((-118519 : ℚ) / 576000000000000)),
    ([4, -6, -2, -6], ((-25807 : ℚ) / 230400000000000)),
    ([5, -2, -2, -6], ((-483 : ℚ) / 1000000000000)),
    ([5, -2, 5, 6], ((-4997 : ℚ) / 16000000000000)),
    ([6, -2, -2, 5], ((-24723 : ℚ) / 64000000000000)),
    ([6, -1, -3, 6], ((-610547 : ℚ) / 576000000000000)),
    ([6, 2, 2, -5], ((-483 : ℚ) / 1000000000000)),
    ([6, 2, 2, 5], ((-3439 : ℚ) / 12800000000000)),
    ([6, 2, 4, 4], ((-62257 : ℚ) / 192000000000000)),
    ([6, 2, 5, 4], ((-21571 : ℚ) / 14400000000000)),
    ([6, 2, 5, 5], ((-8707 : ℚ) / 72000000000000)),
    ([6, 2, 5, 6], ((-216013 : ℚ) / 288000000000000)),
    ([6, 2, 6, -4], ((-25807 : ℚ) / 230400000000000)),
    ([6, 2, 6, 2], ((-15343 : ℚ) / 28800000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf558
