module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf585

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 126 13

def table : RawPoly :=
  [
    ([], ((5005849 : ℚ) / 576000000000000)),
    ([-6, -6, 1, 4], ((-216487 : ℚ) / 576000000000000)),
    ([-6, -5, 1, 3], ((-25857 : ℚ) / 64000000000000)),
    ([-6, -3, 1, 3], ((-42637 : ℚ) / 384000000000000)),
    ([-5, -2, 1, 5], ((-54979 : ℚ) / 288000000000000)),
    ([-5, -1, 2, 5], ((-54979 : ℚ) / 288000000000000)),
    ([-5, -1, 3, -5], ((-30331 : ℚ) / 384000000000000)),
    ([-5, -1, 3, 3], ((-271057 : ℚ) / 1152000000000000)),
    ([-5, -1, 3, 4], ((-12583 : ℚ) / 76800000000000)),
    ([-5, -1, 4, -6], ((-192059 : ℚ) / 230400000000000)),
    ([-5, -1, 6, -1], ((-242003 : ℚ) / 576000000000000)),
    ([-4, -3, 1, 5], ((-12583 : ℚ) / 76800000000000)),
    ([-4, -3, 6, -4], ((-78773 : ℚ) / 192000000000000)),
    ([-4, -1, 6, -4], ((-27119 : ℚ) / 576000000000000)),
    ([-4, -1, 6, 6], ((-216487 : ℚ) / 576000000000000)),
    ([-3, -3, 1, 3], ((-206729 : ℚ) / 288000000000000)),
    ([-3, -3, 1, 5], ((-271057 : ℚ) / 1152000000000000)),
    ([-3, -1, 3, 3], ((-206729 : ℚ) / 288000000000000)),
    ([-3, -1, 3, 6], ((-42637 : ℚ) / 384000000000000)),
    ([-3, -1, 4, -3], ((-205367 : ℚ) / 576000000000000)),
    ([-3, -1, 5, 6], ((-25857 : ℚ) / 64000000000000)),
    ([1, -6, 1, 5], ((-242003 : ℚ) / 576000000000000)),
    ([3, -4, 1, 3], ((-205367 : ℚ) / 576000000000000)),
    ([4, -6, 1, 4], ((-27119 : ℚ) / 576000000000000)),
    ([4, -6, 3, 4], ((-78773 : ℚ) / 192000000000000)),
    ([5, -3, 1, 5], ((-30331 : ℚ) / 384000000000000)),
    ([6, -4, 1, 5], ((-192059 : ℚ) / 230400000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf585
