module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf540

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 38 13

def table : RawPoly :=
  [
    ([], ((1941221 : ℚ) / 192000000000000)),
    ([-4, -1, -4, -4], ((-127399 : ℚ) / 576000000000000)),
    ([-3, -1, -4, -1], ((-93391 : ℚ) / 288000000000000)),
    ([-1, -4, -4, -4], ((-32461 : ℚ) / 72000000000000)),
    ([-1, -1, -4, -4], ((-18349 : ℚ) / 72000000000000)),
    ([-1, 3, 5, -2], ((-10529 : ℚ) / 64000000000000)),
    ([-1, 4, 5, -6], ((-104171 : ℚ) / 1152000000000000)),
    ([-1, 4, 5, -2], ((-241631 : ℚ) / 576000000000000)),
    ([-1, 4, 6, -5], ((-152669 : ℚ) / 1152000000000000)),
    ([1, -5, -4, -1], ((-272509 : ℚ) / 576000000000000)),
    ([1, -5, 1, -5], ((-392891 : ℚ) / 288000000000000)),
    ([1, 4, 1, 3], ((-93391 : ℚ) / 288000000000000)),
    ([1, 4, 5, -2], ((-889459 : ℚ) / 1152000000000000)),
    ([1, 4, 5, -1], ((-272509 : ℚ) / 576000000000000)),
    ([2, -6, -1, -3], ((-2251 : ℚ) / 38400000000000)),
    ([2, -5, -4, -1], ((-889459 : ℚ) / 1152000000000000)),
    ([2, -5, -4, 1], ((-241631 : ℚ) / 576000000000000)),
    ([2, -5, -3, 1], ((-10529 : ℚ) / 64000000000000)),
    ([3, 1, 6, -2], ((-2251 : ℚ) / 38400000000000)),
    ([4, 4, 1, -5], ((-63191 : ℚ) / 192000000000000)),
    ([4, 4, 1, 1], ((-18349 : ℚ) / 72000000000000)),
    ([4, 4, 1, 4], ((-127399 : ℚ) / 576000000000000)),
    ([4, 4, 4, 1], ((-32461 : ℚ) / 72000000000000)),
    ([5, -6, -4, 1], ((-152669 : ℚ) / 1152000000000000)),
    ([5, -1, -4, -4], ((-63191 : ℚ) / 192000000000000)),
    ([5, -1, 5, -1], ((-392891 : ℚ) / 288000000000000)),
    ([6, -5, -4, 1], ((-104171 : ℚ) / 1152000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf540
