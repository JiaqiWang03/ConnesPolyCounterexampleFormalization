module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf536

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 0 12

def table : RawPoly :=
  [
    ([], ((3907411 : ℚ) / 576000000000000)),
    ([-5, -4, -5, 1], ((-1223 : ℚ) / 4500000000000)),
    ([-5, -4, -3, -1], ((-116621 : ℚ) / 192000000000000)),
    ([-4, -2, -3, -1], ((-4151 : ℚ) / 144000000000000)),
    ([-3, -6, -5, 1], ((-58441 : ℚ) / 288000000000000)),
    ([-3, -6, -3, -1], ((-93391 : ℚ) / 288000000000000)),
    ([-3, 2, -5, 2], ((-8849 : ℚ) / 23040000000000)),
    ([-2, 5, -4, -6], ((-46951 : ℚ) / 576000000000000)),
    ([-2, 5, -2, -6], ((-22321 : ℚ) / 1152000000000000)),
    ([-2, 5, -2, -4], ((-4997 : ℚ) / 16000000000000)),
    ([-2, 5, -2, -2], ((-99487 : ℚ) / 1152000000000000)),
    ([-2, 5, -2, 3], ((-8849 : ℚ) / 23040000000000)),
    ([-1, 5, 4, 5], ((-1223 : ℚ) / 4500000000000)),
    ([-1, 5, 6, -2], ((-37033 : ℚ) / 76800000000000)),
    ([-1, 5, 6, 3], ((-58441 : ℚ) / 288000000000000)),
    ([1, 3, 2, 4], ((-4151 : ℚ) / 144000000000000)),
    ([1, 3, 4, 5], ((-116621 : ℚ) / 192000000000000)),
    ([1, 3, 6, -2], ((-113437 : ℚ) / 192000000000000)),
    ([1, 3, 6, 3], ((-93391 : ℚ) / 288000000000000)),
    ([2, -6, -5, 1], ((-37033 : ℚ) / 76800000000000)),
    ([2, -6, -3, -1], ((-113437 : ℚ) / 192000000000000)),
    ([2, 2, -5, 2], ((-99487 : ℚ) / 1152000000000000)),
    ([4, 2, -5, 2], ((-4997 : ℚ) / 16000000000000)),
    ([6, 2, -5, 2], ((-22321 : ℚ) / 1152000000000000)),
    ([6, 4, -5, 2], ((-46951 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf536
