module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf516

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 89 13

def table : RawPoly :=
  [
    ([], ((151657 : ℚ) / 24000000000000)),
    ([-6, 4, -6, -6], ((-112579 : ℚ) / 192000000000000)),
    ([-2, 6, -4, -4], ((-49039 : ℚ) / 1152000000000000)),
    ([-2, 6, -3, -2], ((-601 : ℚ) / 115200000000000)),
    ([-2, 6, -3, -1], ((-41039 : ℚ) / 72000000000000)),
    ([-2, 6, 4, -5], ((-214249 : ℚ) / 288000000000000)),
    ([-1, 4, -6, -6], ((-25807 : ℚ) / 230400000000000)),
    ([1, 3, -6, -6], ((-18629 : ℚ) / 64000000000000)),
    ([1, 3, -6, 2], ((-41039 : ℚ) / 72000000000000)),
    ([1, 4, -6, -3], ((-20561 : ℚ) / 192000000000000)),
    ([2, 2, -6, -3], ((-32107 : ℚ) / 288000000000000)),
    ([2, 3, -6, -6], ((-9829 : ℚ) / 57600000000000)),
    ([2, 3, -6, 2], ((-601 : ℚ) / 115200000000000)),
    ([3, -4, -6, -4], ((-29663 : ℚ) / 576000000000000)),
    ([3, 6, -4, -1], ((-20561 : ℚ) / 192000000000000)),
    ([3, 6, -2, -4], ((-3349 : ℚ) / 23040000000000)),
    ([3, 6, -2, -2], ((-32107 : ℚ) / 288000000000000)),
    ([4, 2, -6, -3], ((-3349 : ℚ) / 23040000000000)),
    ([4, 4, -6, -6], ((-128059 : ℚ) / 576000000000000)),
    ([4, 4, -6, 2], ((-49039 : ℚ) / 1152000000000000)),
    ([4, 6, 4, -3], ((-29663 : ℚ) / 576000000000000)),
    ([5, -4, -6, 2], ((-214249 : ℚ) / 288000000000000)),
    ([6, 6, -4, -4], ((-128059 : ℚ) / 576000000000000)),
    ([6, 6, -4, 1], ((-25807 : ℚ) / 230400000000000)),
    ([6, 6, -4, 6], ((-112579 : ℚ) / 192000000000000)),
    ([6, 6, -3, -2], ((-9829 : ℚ) / 57600000000000)),
    ([6, 6, -3, -1], ((-18629 : ℚ) / 64000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf516
