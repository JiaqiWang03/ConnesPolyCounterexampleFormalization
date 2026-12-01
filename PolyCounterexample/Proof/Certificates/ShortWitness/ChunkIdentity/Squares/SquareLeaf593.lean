module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf593

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 190 13

def table : RawPoly :=
  [
    ([], ((14437 : ℚ) / 3200000000000)),
    ([-6, -6, 5, -6], ((-46747 : ℚ) / 115200000000000)),
    ([-6, -5, 4, -2], ((-272509 : ℚ) / 1152000000000000)),
    ([-6, -3, 5, -2], ((-369 : ℚ) / 16000000000000)),
    ([-3, -3, 6, -2], ((-6239 : ℚ) / 576000000000000)),
    ([-3, -3, 6, 2], ((-4309 : ℚ) / 96000000000000)),
    ([-2, -6, 3, 3], ((-4309 : ℚ) / 96000000000000)),
    ([-2, -6, 5, -3], ((-124087 : ℚ) / 576000000000000)),
    ([-1, -5, 4, -6], ((-126083 : ℚ) / 288000000000000)),
    ([-1, -5, 4, -2], ((-4069 : ℚ) / 38400000000000)),
    ([-1, -4, 5, -3], ((-2251 : ℚ) / 76800000000000)),
    ([1, -5, 4, -2], ((-59719 : ℚ) / 192000000000000)),
    ([1, -4, 6, -5], ((-40169 : ℚ) / 288000000000000)),
    ([2, -6, 3, 3], ((-6239 : ℚ) / 576000000000000)),
    ([2, -6, 4, -3], ((-1869 : ℚ) / 16000000000000)),
    ([2, -5, 3, 6], ((-369 : ℚ) / 16000000000000)),
    ([2, -4, 5, -1], ((-59719 : ℚ) / 192000000000000)),
    ([2, -4, 5, 1], ((-4069 : ℚ) / 38400000000000)),
    ([2, -4, 5, 6], ((-272509 : ℚ) / 1152000000000000)),
    ([2, -4, 6, -5], ((-5723 : ℚ) / 32000000000000)),
    ([3, -5, 4, 1], ((-2251 : ℚ) / 76800000000000)),
    ([3, -5, 6, 2], ((-124087 : ℚ) / 576000000000000)),
    ([3, -4, 6, -2], ((-1869 : ℚ) / 16000000000000)),
    ([5, -6, 4, -2], ((-5723 : ℚ) / 32000000000000)),
    ([5, -6, 4, -1], ((-40169 : ℚ) / 288000000000000)),
    ([6, -5, 6, 6], ((-46747 : ℚ) / 115200000000000)),
    ([6, -4, 5, 1], ((-126083 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf593
