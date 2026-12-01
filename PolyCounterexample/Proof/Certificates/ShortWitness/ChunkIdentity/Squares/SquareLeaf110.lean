module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf110

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares00 69 7

def table : RawPoly :=
  [
    ([], ((1347992105287 : ℚ) / 1728000000000000)),
    ([-6], ((-673683093173 : ℚ) / 3456000000000000)),
    ([-6, -1], ((-1054013 : ℚ) / 288000000000000)),
    ([-6, -1, -5], ((1054013 : ℚ) / 288000000000000)),
    ([-5], ((-674191617287 : ℚ) / 3456000000000000)),
    ([-1], ((-25956833 : ℚ) / 288000000000000)),
    ([-1, -6], ((4183061 : ℚ) / 1152000000000000)),
    ([-1, -5], ((13907981 : ℚ) / 384000000000000)),
    ([1], ((-25956833 : ℚ) / 288000000000000)),
    ([1, 6], ((-1054013 : ℚ) / 288000000000000)),
    ([5], ((-674191617287 : ℚ) / 3456000000000000)),
    ([5, -6], ((18788719 : ℚ) / 1152000000000000)),
    ([5, 1], ((13907981 : ℚ) / 384000000000000)),
    ([5, 1, 6], ((1054013 : ℚ) / 288000000000000)),
    ([6], ((-673683093173 : ℚ) / 3456000000000000)),
    ([6, -5], ((18788719 : ℚ) / 1152000000000000)),
    ([6, 1], ((4183061 : ℚ) / 1152000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf110
