module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf544

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 63 13

def table : RawPoly :=
  [
    ([], ((10837321 : ℚ) / 576000000000000)),
    ([-6, -4, -3, -6], ((-1194919 : ℚ) / 576000000000000)),
    ([-6, -1, -3, -6], ((-160597 : ℚ) / 115200000000000)),
    ([-6, 4, -1, -6], ((-78773 : ℚ) / 192000000000000)),
    ([-6, 4, -1, -5], ((-188329 : ℚ) / 576000000000000)),
    ([-6, 4, -1, 5], ((-192059 : ℚ) / 230400000000000)),
    ([-6, 4, 1, -5], ((-633127 : ℚ) / 576000000000000)),
    ([-6, 4, 5, -2], ((-104171 : ℚ) / 1152000000000000)),
    ([-6, 4, 5, 1], ((-1351297 : ℚ) / 1152000000000000)),
    ([-5, 1, -4, 6], ((-192059 : ℚ) / 230400000000000)),
    ([-5, 2, -3, -6], ((-256099 : ℚ) / 576000000000000)),
    ([-4, -1, -3, -6], ((-71399 : ℚ) / 96000000000000)),
    ([-3, -2, -3, -6], ((-7711 : ℚ) / 36000000000000)),
    ([-1, -5, -4, 6], ((-1351297 : ℚ) / 1152000000000000)),
    ([-1, -5, -1, -5], ((-51803 : ℚ) / 192000000000000)),
    ([2, -5, -4, 6], ((-104171 : ℚ) / 1152000000000000)),
    ([2, 2, -3, -6], ((-10799 : ℚ) / 576000000000000)),
    ([5, -1, -4, 6], ((-633127 : ℚ) / 576000000000000)),
    ([5, 1, -4, 6], ((-188329 : ℚ) / 576000000000000)),
    ([5, 1, 5, 1], ((-51803 : ℚ) / 192000000000000)),
    ([5, 2, -3, -6], ((-60341 : ℚ) / 192000000000000)),
    ([6, 1, -4, 6], ((-78773 : ℚ) / 192000000000000)),
    ([6, 3, -2, -5], ((-60341 : ℚ) / 192000000000000)),
    ([6, 3, -2, -2], ((-10799 : ℚ) / 576000000000000)),
    ([6, 3, -2, 5], ((-256099 : ℚ) / 576000000000000)),
    ([6, 3, 1, 4], ((-71399 : ℚ) / 96000000000000)),
    ([6, 3, 1, 6], ((-160597 : ℚ) / 115200000000000)),
    ([6, 3, 2, 3], ((-7711 : ℚ) / 36000000000000)),
    ([6, 3, 4, 6], ((-1194919 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf544
