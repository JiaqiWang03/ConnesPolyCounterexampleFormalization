module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf582

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 101 12

def table : RawPoly :=
  [
    ([], ((4503583 : ℚ) / 288000000000000)),
    ([-6, -6, 1, -4], ((-1031 : ℚ) / 7200000000000)),
    ([-6, -3, 1, -3], ((-167489 : ℚ) / 230400000000000)),
    ([-5, -3, 1, -3], ((-875189 : ℚ) / 1152000000000000)),
    ([-4, -6, 1, -4], ((-30131 : ℚ) / 36000000000000)),
    ([-4, -5, 1, -3], ((-429539 : ℚ) / 288000000000000)),
    ([-4, -3, 1, -3], ((-649961 : ℚ) / 1152000000000000)),
    ([-2, -6, 1, -4], ((-194533 : ℚ) / 288000000000000)),
    ([-2, -6, 1, -3], ((-216337 : ℚ) / 144000000000000)),
    ([1, -4, 1, -3], ((-12343 : ℚ) / 128000000000000)),
    ([3, -6, 1, -4], ((-456019 : ℚ) / 576000000000000)),
    ([3, -1, 3, 4], ((-649961 : ℚ) / 1152000000000000)),
    ([3, -1, 3, 5], ((-875189 : ℚ) / 1152000000000000)),
    ([3, -1, 3, 6], ((-167489 : ℚ) / 230400000000000)),
    ([3, -1, 4, -1], ((-12343 : ℚ) / 128000000000000)),
    ([3, -1, 5, 4], ((-429539 : ℚ) / 288000000000000)),
    ([3, -1, 6, 2], ((-216337 : ℚ) / 144000000000000)),
    ([4, -6, 1, -4], ((-7219 : ℚ) / 115200000000000)),
    ([4, -1, 4, -5], ((-1207 : ℚ) / 7200000000000)),
    ([4, -1, 6, -4], ((-7219 : ℚ) / 115200000000000)),
    ([4, -1, 6, -3], ((-456019 : ℚ) / 576000000000000)),
    ([4, -1, 6, 2], ((-194533 : ℚ) / 288000000000000)),
    ([4, -1, 6, 4], ((-30131 : ℚ) / 36000000000000)),
    ([4, -1, 6, 6], ((-1031 : ℚ) / 7200000000000)),
    ([5, -4, 1, -4], ((-1207 : ℚ) / 7200000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf582
