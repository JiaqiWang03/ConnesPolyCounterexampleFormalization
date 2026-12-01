module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf523

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 127 13

def table : RawPoly :=
  [
    ([], ((4299829017457 : ℚ) / 401007168000000000000)),
    ([-6, -2, -6, 3], ((-186827 : ℚ) / 288000000000000)),
    ([-6, 2, -6, 3], ((-527494158151 : ℚ) / 401007168000000000000)),
    ([-4, 6, -4, -4], ((-112579 : ℚ) / 192000000000000)),
    ([-4, 6, -4, 1], ((-24041 : ℚ) / 48000000000000)),
    ([-4, 6, -2, -5], ((-40169 : ℚ) / 288000000000000)),
    ([-4, 6, -2, -4], ((-78773 : ℚ) / 192000000000000)),
    ([-4, 6, -2, -3], ((-126083 : ℚ) / 288000000000000)),
    ([-3, -6, -6, 3], ((-810983 : ℚ) / 1152000000000000)),
    ([-3, -6, -3, -3], ((-172661 : ℚ) / 576000000000000)),
    ([-3, 6, -2, 6], ((-527494158151 : ℚ) / 401007168000000000000)),
    ([-3, 6, 2, -4], ((-40169 : ℚ) / 288000000000000)),
    ([-3, 6, 2, 6], ((-186827 : ℚ) / 288000000000000)),
    ([-3, 6, 4, -5], ((-2657 : ℚ) / 24000000000000)),
    ([-3, 6, 4, -3], ((-599 : ℚ) / 57600000000000)),
    ([-3, 6, 4, 1], ((-33463 : ℚ) / 576000000000000)),
    ([-3, 6, 6, 3], ((-810983 : ℚ) / 1152000000000000)),
    ([-1, -4, -6, 3], ((-33463 : ℚ) / 576000000000000)),
    ([-1, 4, -6, 4], ((-24041 : ℚ) / 48000000000000)),
    ([3, -4, -6, 3], ((-599 : ℚ) / 57600000000000)),
    ([3, 2, -6, 4], ((-126083 : ℚ) / 288000000000000)),
    ([3, 3, 6, 3], ((-172661 : ℚ) / 576000000000000)),
    ([4, -2, -6, 3], ((-40169 : ℚ) / 288000000000000)),
    ([4, 2, -6, 4], ((-78773 : ℚ) / 192000000000000)),
    ([4, 4, -6, 4], ((-112579 : ℚ) / 192000000000000)),
    ([5, -4, -6, 3], ((-2657 : ℚ) / 24000000000000)),
    ([5, 2, -6, 4], ((-40169 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf523
