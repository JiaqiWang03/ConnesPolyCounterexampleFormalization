module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf562

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 191 13

def table : RawPoly :=
  [
    ([], ((70397368377 : ℚ) / 6027584000000000000)),
    ([-6, -2, -2, 5], ((-29057 : ℚ) / 192000000000000)),
    ([-5, -4, -2, 5], ((-194569 : ℚ) / 144000000000000)),
    ([-5, -3, -2, 5], ((-30411 : ℚ) / 32000000000000)),
    ([-5, 2, 2, 6], ((-29057 : ℚ) / 192000000000000)),
    ([-5, 2, 3, -6], ((-69389 : ℚ) / 144000000000000)),
    ([-5, 2, 3, -5], ((-22321 : ℚ) / 1152000000000000)),
    ([-5, 2, 3, 3], ((-283 : ℚ) / 600000000000)),
    ([-5, 2, 3, 5], ((-30411 : ℚ) / 32000000000000)),
    ([-5, 2, 4, 5], ((-194569 : ℚ) / 144000000000000)),
    ([-5, 2, 5, 2], ((-27829 : ℚ) / 144000000000000)),
    ([-5, 2, 6, 2], ((-256169 : ℚ) / 288000000000000)),
    ([-4, -5, -2, -2], ((-8707 : ℚ) / 72000000000000)),
    ([-3, -3, -2, 5], ((-283 : ℚ) / 600000000000)),
    ([-3, 2, 5, 2], ((-13147 : ℚ) / 48000000000000)),
    ([-3, 2, 6, 2], ((-13873 : ℚ) / 288000000000000)),
    ([-2, -6, -2, 3], ((-13873 : ℚ) / 288000000000000)),
    ([-2, -6, -2, 5], ((-256169 : ℚ) / 288000000000000)),
    ([-2, -5, -2, -2], ((-25133193037 : ℚ) / 54248256000000000000)),
    ([-2, -5, -2, 3], ((-13147 : ℚ) / 48000000000000)),
    ([-2, -5, -2, 5], ((-27829 : ℚ) / 144000000000000)),
    ([-2, -5, 3, -5], ((-15293 : ℚ) / 36000000000000)),
    ([2, 2, 5, 2], ((-25133193037 : ℚ) / 54248256000000000000)),
    ([2, 2, 5, 4], ((-8707 : ℚ) / 72000000000000)),
    ([5, -3, -2, 5], ((-22321 : ℚ) / 1152000000000000)),
    ([5, -3, 5, 2], ((-15293 : ℚ) / 36000000000000)),
    ([6, -3, -2, 5], ((-69389 : ℚ) / 144000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf562
