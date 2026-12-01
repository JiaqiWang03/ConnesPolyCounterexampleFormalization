module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf520

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 102 12

def table : RawPoly :=
  [
    ([], ((1045027 : ℚ) / 96000000000000)),
    ([-6, -2, -6, -2], ((-26247 : ℚ) / 64000000000000)),
    ([-6, 3, -6, -2], ((-36041 : ℚ) / 576000000000000)),
    ([-5, -4, -6, -2], ((-351097 : ℚ) / 288000000000000)),
    ([-5, -3, -6, -2], ((-94537 : ℚ) / 384000000000000)),
    ([-1, -3, -6, -2], ((-246011 : ℚ) / 576000000000000)),
    ([1, 4, -5, -1], ((-62759 : ℚ) / 144000000000000)),
    ([1, 5, -4, -1], ((-62759 : ℚ) / 144000000000000)),
    ([1, 5, -2, -2], ((-270461 : ℚ) / 288000000000000)),
    ([2, 2, -5, -1], ((-270461 : ℚ) / 288000000000000)),
    ([2, 6, -3, 6], ((-36041 : ℚ) / 576000000000000)),
    ([2, 6, 2, -4], ((-68971 : ℚ) / 128000000000000)),
    ([2, 6, 2, -3], ((-1223 : ℚ) / 4500000000000)),
    ([2, 6, 2, 6], ((-26247 : ℚ) / 64000000000000)),
    ([2, 6, 3, -4], ((-6209 : ℚ) / 57600000000000)),
    ([2, 6, 3, 1], ((-246011 : ℚ) / 576000000000000)),
    ([2, 6, 3, 5], ((-94537 : ℚ) / 384000000000000)),
    ([2, 6, 4, -5], ((-268943 : ℚ) / 576000000000000)),
    ([2, 6, 4, -3], ((-91451 : ℚ) / 288000000000000)),
    ([2, 6, 4, 5], ((-351097 : ℚ) / 288000000000000)),
    ([3, -4, -6, -2], ((-91451 : ℚ) / 288000000000000)),
    ([3, -2, -6, -2], ((-1223 : ℚ) / 4500000000000)),
    ([4, -3, -6, -2], ((-6209 : ℚ) / 57600000000000)),
    ([4, -2, -6, -2], ((-68971 : ℚ) / 128000000000000)),
    ([5, -4, -6, -2], ((-268943 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf520
