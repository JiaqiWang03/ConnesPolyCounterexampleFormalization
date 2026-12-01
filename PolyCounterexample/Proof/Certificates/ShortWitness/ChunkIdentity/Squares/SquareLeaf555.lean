module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf555

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 140 13

def table : RawPoly :=
  [
    ([], ((725747 : ℚ) / 57600000000000)),
    ([-6, -6, -3, 2], ((-63191 : ℚ) / 192000000000000)),
    ([-6, 3, -2, 5], ((-100639 : ℚ) / 384000000000000)),
    ([-6, 3, -1, -6], ((-74501 : ℚ) / 96000000000000)),
    ([-5, -1, -3, 2], ((-433759 : ℚ) / 288000000000000)),
    ([-5, 1, -3, 2], ((-166501 : ℚ) / 1152000000000000)),
    ([-5, 2, -3, 2], ((-51017 : ℚ) / 115200000000000)),
    ([-5, 2, -3, 6], ((-100639 : ℚ) / 384000000000000)),
    ([-2, 3, -2, 5], ((-51017 : ℚ) / 115200000000000)),
    ([-2, 3, -1, -2], ((-152603 : ℚ) / 288000000000000)),
    ([-2, 3, -1, -1], ((-12343 : ℚ) / 128000000000000)),
    ([-2, 3, -1, 5], ((-166501 : ℚ) / 1152000000000000)),
    ([-2, 3, 1, -4], ((-34331 : ℚ) / 384000000000000)),
    ([-2, 3, 1, 1], ((-761 : ℚ) / 144000000000000)),
    ([-2, 3, 1, 5], ((-433759 : ℚ) / 288000000000000)),
    ([-2, 3, 4, -1], ((-149309 : ℚ) / 115200000000000)),
    ([-2, 3, 4, 1], ((-45919 : ℚ) / 72000000000000)),
    ([-2, 3, 5, 1], ((-106157 : ℚ) / 576000000000000)),
    ([-2, 3, 6, 6], ((-63191 : ℚ) / 192000000000000)),
    ([-1, -5, -3, 2], ((-106157 : ℚ) / 576000000000000)),
    ([-1, -4, -3, 2], ((-45919 : ℚ) / 72000000000000)),
    ([-1, -1, -3, 2], ((-761 : ℚ) / 144000000000000)),
    ([1, -4, -3, 2], ((-149309 : ℚ) / 115200000000000)),
    ([1, 1, -3, 2], ((-12343 : ℚ) / 128000000000000)),
    ([2, 1, -3, 2], ((-152603 : ℚ) / 288000000000000)),
    ([4, -1, -3, 2], ((-34331 : ℚ) / 384000000000000)),
    ([6, 1, -3, 6], ((-74501 : ℚ) / 96000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf555
