module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf589

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 152 12

def table : RawPoly :=
  [
    ([], ((5770391 : ℚ) / 576000000000000)),
    ([-6, -6, 2, 3], ((-12649 : ℚ) / 57600000000000)),
    ([-5, -5, 2, 2], ((-923 : ℚ) / 1600000000000)),
    ([-3, -2, 4, -5], ((-175837 : ℚ) / 288000000000000)),
    ([-3, -2, 5, 1], ((-301759 : ℚ) / 576000000000000)),
    ([-3, -2, 6, -3], ((-36137 : ℚ) / 48000000000000)),
    ([-3, -2, 6, -1], ((-29833 : ℚ) / 230400000000000)),
    ([-3, -2, 6, 6], ((-12649 : ℚ) / 57600000000000)),
    ([-2, -2, 5, 5], ((-923 : ℚ) / 1600000000000)),
    ([-2, -2, 6, -1], ((-90751 : ℚ) / 192000000000000)),
    ([-1, -5, 2, -1], ((-132071 : ℚ) / 230400000000000)),
    ([-1, -5, 2, 3], ((-301759 : ℚ) / 576000000000000)),
    ([-1, -3, 2, -1], ((-5681 : ℚ) / 36000000000000)),
    ([1, -6, 2, -3], ((-51407 : ℚ) / 576000000000000)),
    ([1, -6, 2, 2], ((-90751 : ℚ) / 192000000000000)),
    ([1, -6, 2, 3], ((-29833 : ℚ) / 230400000000000)),
    ([1, -2, 3, 1], ((-5681 : ℚ) / 36000000000000)),
    ([1, -2, 5, 1], ((-132071 : ℚ) / 230400000000000)),
    ([3, -6, 2, -4], ((-152669 : ℚ) / 1152000000000000)),
    ([3, -6, 2, 3], ((-36137 : ℚ) / 48000000000000)),
    ([3, -2, 6, -1], ((-51407 : ℚ) / 576000000000000)),
    ([4, -2, 6, -5], ((-221849 : ℚ) / 288000000000000)),
    ([4, -2, 6, -3], ((-152669 : ℚ) / 1152000000000000)),
    ([5, -6, 2, -4], ((-221849 : ℚ) / 288000000000000)),
    ([5, -4, 2, 3], ((-175837 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf589
