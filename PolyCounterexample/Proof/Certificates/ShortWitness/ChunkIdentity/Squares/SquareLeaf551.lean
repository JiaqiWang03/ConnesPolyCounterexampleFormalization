module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf551

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 102 12

def table : RawPoly :=
  [
    ([], ((93055484333 : ℚ) / 9030009600000000000)),
    ([-6, -4, -3, -3], ((-27330798197 : ℚ) / 180600192000000000000)),
    ([-5, 1, -3, -1], ((-5593 : ℚ) / 38400000000000)),
    ([-4, 1, -3, -1], ((-133433 : ℚ) / 384000000000000)),
    ([-3, 1, -3, -2], ((-167489 : ℚ) / 230400000000000)),
    ([1, 3, -2, -6], ((-419 : ℚ) / 96000000000000)),
    ([1, 3, -1, -4], ((-42637 : ℚ) / 384000000000000)),
    ([1, 3, -1, 4], ((-133433 : ℚ) / 384000000000000)),
    ([1, 3, -1, 5], ((-5593 : ℚ) / 38400000000000)),
    ([1, 3, 1, -5], ((-52297 : ℚ) / 144000000000000)),
    ([2, 3, -1, 3], ((-167489 : ℚ) / 230400000000000)),
    ([2, 3, 1, -5], ((-433759 : ℚ) / 288000000000000)),
    ([2, 3, 2, -6], ((-26981 : ℚ) / 288000000000000)),
    ([2, 3, 5, -4], ((-269113 : ℚ) / 576000000000000)),
    ([3, 3, 4, -6], ((-59753 : ℚ) / 288000000000000)),
    ([3, 3, 4, 6], ((-27330798197 : ℚ) / 180600192000000000000)),
    ([4, -5, -3, -2], ((-269113 : ℚ) / 576000000000000)),
    ([4, -5, -2, -6], ((-49349 : ℚ) / 48000000000000)),
    ([4, 1, -3, -1], ((-42637 : ℚ) / 384000000000000)),
    ([5, -1, -3, -2], ((-433759 : ℚ) / 288000000000000)),
    ([5, -1, -3, -1], ((-52297 : ℚ) / 144000000000000)),
    ([6, -4, -3, -3], ((-59753 : ℚ) / 288000000000000)),
    ([6, -2, -3, -2], ((-26981 : ℚ) / 288000000000000)),
    ([6, 2, -3, -1], ((-419 : ℚ) / 96000000000000)),
    ([6, 2, 5, -4], ((-49349 : ℚ) / 48000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf551
