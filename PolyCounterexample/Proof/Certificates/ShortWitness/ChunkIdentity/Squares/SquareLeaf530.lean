module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf530

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 178 13

def table : RawPoly :=
  [
    ([], ((893353 : ℚ) / 57600000000000)),
    ([-6, -5, -5, -2], ((-1193 : ℚ) / 115200000000000)),
    ([-6, -5, -4, 1], ((-21359 : ℚ) / 96000000000000)),
    ([-5, 2, -5, -1], ((-22321 : ℚ) / 1152000000000000)),
    ([-3, 2, -5, -1], ((-889459 : ℚ) / 1152000000000000)),
    ([-2, -6, -5, -2], ((-484673 : ℚ) / 576000000000000)),
    ([-2, -6, -4, 1], ((-150559 : ℚ) / 144000000000000)),
    ([-2, -1, -5, -1], ((-64961 : ℚ) / 64000000000000)),
    ([-1, -1, -5, -1], ((-26053 : ℚ) / 72000000000000)),
    ([-1, 4, -5, -1], ((-36137 : ℚ) / 48000000000000)),
    ([-1, 4, 5, 6], ((-21359 : ℚ) / 96000000000000)),
    ([-1, 4, 6, 2], ((-150559 : ℚ) / 144000000000000)),
    ([1, 5, -4, -6], ((-27657 : ℚ) / 64000000000000)),
    ([1, 5, -4, -4], ((-12649 : ℚ) / 57600000000000)),
    ([1, 5, -4, 1], ((-36137 : ℚ) / 48000000000000)),
    ([1, 5, -2, -5], ((-30411 : ℚ) / 64000000000000)),
    ([1, 5, -2, 3], ((-889459 : ℚ) / 1152000000000000)),
    ([1, 5, -2, 5], ((-22321 : ℚ) / 1152000000000000)),
    ([1, 5, 1, -2], ((-76169 : ℚ) / 48000000000000)),
    ([1, 5, 1, 1], ((-26053 : ℚ) / 72000000000000)),
    ([1, 5, 1, 2], ((-64961 : ℚ) / 64000000000000)),
    ([2, -1, -5, -1], ((-76169 : ℚ) / 48000000000000)),
    ([2, 5, 5, 6], ((-1193 : ℚ) / 115200000000000)),
    ([2, 5, 6, 2], ((-484673 : ℚ) / 576000000000000)),
    ([4, 4, -5, -1], ((-12649 : ℚ) / 57600000000000)),
    ([5, 2, -5, -1], ((-30411 : ℚ) / 64000000000000)),
    ([6, 4, -5, -1], ((-27657 : ℚ) / 64000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf530
