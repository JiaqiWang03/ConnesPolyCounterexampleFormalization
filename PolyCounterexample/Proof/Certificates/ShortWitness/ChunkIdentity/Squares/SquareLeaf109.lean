module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf109

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares00 66 3

def table : RawPoly :=
  [
    ([], ((3810274034263 : ℚ) / 221368896000000000000)),
    ([-6], ((-861169 : ℚ) / 576000000000000)),
    ([-6, -1], ((-12869 : ℚ) / 72000000000000)),
    ([-6, -1, -6], ((12869 : ℚ) / 72000000000000)),
    ([-6, -1, -5], ((-131053 : ℚ) / 115200000000000)),
    ([-6, -1, -5, -5], ((131053 : ℚ) / 115200000000000)),
    ([-6, 3], ((14858395981 : ℚ) / 88547558400000000000)),
    ([-5], ((-48479 : ℚ) / 11520000000000)),
    ([-3], ((-353737 : ℚ) / 115200000000000)),
    ([-3, -1], ((-413827 : ℚ) / 144000000000000)),
    ([-3, -1, -5], ((513977 : ℚ) / 192000000000000)),
    ([-3, -1, -5, -5], ((113377 : ℚ) / 576000000000000)),
    ([-3, 6], ((14858395981 : ℚ) / 88547558400000000000)),
    ([-1], ((87913 : ℚ) / 28800000000000)),
    ([-1, -6], ((-12869 : ℚ) / 72000000000000)),
    ([-1, -5], ((-443333 : ℚ) / 288000000000000)),
    ([-1, -5, -5], ((-128107 : ℚ) / 96000000000000)),
    ([1], ((87913 : ℚ) / 28800000000000)),
    ([1, 3], ((-413827 : ℚ) / 144000000000000)),
    ([1, 6], ((-12869 : ℚ) / 72000000000000)),
    ([3], ((-353737 : ℚ) / 115200000000000)),
    ([5], ((-48479 : ℚ) / 11520000000000)),
    ([5, 1], ((-443333 : ℚ) / 288000000000000)),
    ([5, 1, 3], ((513977 : ℚ) / 192000000000000)),
    ([5, 1, 6], ((-131053 : ℚ) / 115200000000000)),
    ([5, 5, 1], ((-128107 : ℚ) / 96000000000000)),
    ([5, 5, 1, 3], ((113377 : ℚ) / 576000000000000)),
    ([5, 5, 1, 6], ((131053 : ℚ) / 115200000000000)),
    ([6], ((-861169 : ℚ) / 576000000000000)),
    ([6, 1], ((-12869 : ℚ) / 72000000000000)),
    ([6, 1, 6], ((12869 : ℚ) / 72000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf109
