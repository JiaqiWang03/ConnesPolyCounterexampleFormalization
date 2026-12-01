module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf574

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 50 12

def table : RawPoly :=
  [
    ([], ((5472883 : ℚ) / 576000000000000)),
    ([-6, -3, -1, -1], ((-6703 : ℚ) / 288000000000000)),
    ([-5, -5, -1, -2], ((-161429 : ℚ) / 576000000000000)),
    ([-5, -4, -1, -2], ((-94537 : ℚ) / 384000000000000)),
    ([-4, -4, -1, -2], ((-32539 : ℚ) / 288000000000000)),
    ([-3, -6, -1, -2], ((-116621 : ℚ) / 192000000000000)),
    ([-2, -5, -1, -2], ((-106931 : ℚ) / 576000000000000)),
    ([-1, -5, -1, -2], ((-142129 : ℚ) / 115200000000000)),
    ([1, 1, 3, 6], ((-6703 : ℚ) / 288000000000000)),
    ([2, -5, -1, -2], ((-30411 : ℚ) / 64000000000000)),
    ([2, 1, 4, -5], ((-75341 : ℚ) / 128000000000000)),
    ([2, 1, 4, -3], ((-58441 : ℚ) / 288000000000000)),
    ([2, 1, 4, 4], ((-32539 : ℚ) / 288000000000000)),
    ([2, 1, 4, 5], ((-94537 : ℚ) / 384000000000000)),
    ([2, 1, 5, -2], ((-30411 : ℚ) / 64000000000000)),
    ([2, 1, 5, 1], ((-142129 : ℚ) / 115200000000000)),
    ([2, 1, 5, 2], ((-106931 : ℚ) / 576000000000000)),
    ([2, 1, 5, 5], ((-161429 : ℚ) / 576000000000000)),
    ([2, 1, 6, -4], ((-485899 : ℚ) / 1152000000000000)),
    ([2, 1, 6, -3], ((-71573 : ℚ) / 192000000000000)),
    ([2, 1, 6, 3], ((-116621 : ℚ) / 192000000000000)),
    ([3, -6, -1, -2], ((-71573 : ℚ) / 192000000000000)),
    ([3, -4, -1, -2], ((-58441 : ℚ) / 288000000000000)),
    ([4, -6, -1, -2], ((-485899 : ℚ) / 1152000000000000)),
    ([5, -4, -1, -2], ((-75341 : ℚ) / 128000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf574
