module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf592

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 177 13

def table : RawPoly :=
  [
    ([], ((1607257 : ℚ) / 144000000000000)),
    ([-5, -5, 3, -2], ((-367309 : ℚ) / 576000000000000)),
    ([-4, -6, 3, -1], ((-24499 : ℚ) / 64000000000000)),
    ([-4, -6, 3, 1], ((-7171 : ℚ) / 28800000000000)),
    ([-4, -5, 3, -1], ((-44791 : ℚ) / 96000000000000)),
    ([-4, -5, 3, 1], ((-21679 : ℚ) / 38400000000000)),
    ([-4, -5, 3, 2], ((-76169 : ℚ) / 96000000000000)),
    ([-3, -3, 6, -3], ((-301 : ℚ) / 1152000000000)),
    ([-2, -6, 3, -2], ((-13327 : ℚ) / 72000000000000)),
    ([-2, -5, 3, 1], ((-76327 : ℚ) / 192000000000000)),
    ([-2, -3, 5, 4], ((-76169 : ℚ) / 96000000000000)),
    ([-2, -3, 6, -1], ((-3739 : ℚ) / 576000000000000)),
    ([-1, -3, 5, 2], ((-76327 : ℚ) / 192000000000000)),
    ([-1, -3, 5, 4], ((-21679 : ℚ) / 38400000000000)),
    ([-1, -3, 6, 4], ((-7171 : ℚ) / 28800000000000)),
    ([1, -6, 3, -2], ((-149791 : ℚ) / 288000000000000)),
    ([1, -6, 3, 2], ((-3739 : ℚ) / 576000000000000)),
    ([1, -3, 4, -2], ((-627571 : ℚ) / 576000000000000)),
    ([1, -3, 5, 4], ((-44791 : ℚ) / 96000000000000)),
    ([1, -3, 6, -3], ((-1 : ℚ) / 37500000000)),
    ([1, -3, 6, 4], ((-24499 : ℚ) / 64000000000000)),
    ([2, -4, 3, -1], ((-627571 : ℚ) / 576000000000000)),
    ([2, -3, 5, 5], ((-367309 : ℚ) / 576000000000000)),
    ([2, -3, 6, -1], ((-149791 : ℚ) / 288000000000000)),
    ([2, -3, 6, 2], ((-13327 : ℚ) / 72000000000000)),
    ([3, -6, 3, -1], ((-1 : ℚ) / 37500000000)),
    ([3, -6, 3, 3], ((-301 : ℚ) / 1152000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf592
