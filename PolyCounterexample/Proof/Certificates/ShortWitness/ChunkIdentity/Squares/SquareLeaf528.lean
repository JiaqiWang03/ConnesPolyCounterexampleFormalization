module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf528

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 165 13

def table : RawPoly :=
  [
    ([], ((379579 : ℚ) / 48000000000000)),
    ([-6, -4, -5, -2], ((-73139 : ℚ) / 288000000000000)),
    ([-6, -1, -5, -2], ((-425107 : ℚ) / 576000000000000)),
    ([-5, 4, -5, -2], ((-7877 : ℚ) / 288000000000000)),
    ([-4, -6, 1, 1], ((-2657 : ℚ) / 24000000000000)),
    ([-4, -5, -5, -2], ((-3439 : ℚ) / 12800000000000)),
    ([-3, 2, -5, -2], ((-37181 : ℚ) / 57600000000000)),
    ([-1, -1, 6, 4], ((-2657 : ℚ) / 24000000000000)),
    ([1, -2, -5, -2], ((-56701 : ℚ) / 192000000000000)),
    ([2, 2, -5, -2], ((-27829 : ℚ) / 144000000000000)),
    ([2, 5, -4, 5], ((-7877 : ℚ) / 288000000000000)),
    ([2, 5, -2, -2], ((-27829 : ℚ) / 144000000000000)),
    ([2, 5, -2, 3], ((-37181 : ℚ) / 57600000000000)),
    ([2, 5, 1, -4], ((-72647 : ℚ) / 576000000000000)),
    ([2, 5, 1, 6], ((-425107 : ℚ) / 576000000000000)),
    ([2, 5, 2, -6], ((-10507 : ℚ) / 288000000000000)),
    ([2, 5, 2, -3], ((-155533 : ℚ) / 288000000000000)),
    ([2, 5, 2, -1], ((-56701 : ℚ) / 192000000000000)),
    ([2, 5, 4, -6], ((-3349 : ℚ) / 23040000000000)),
    ([2, 5, 4, 6], ((-73139 : ℚ) / 288000000000000)),
    ([2, 5, 5, -4], ((-330131 : ℚ) / 576000000000000)),
    ([2, 5, 5, 4], ((-3439 : ℚ) / 12800000000000)),
    ([3, -2, -5, -2], ((-155533 : ℚ) / 288000000000000)),
    ([4, -5, -5, -2], ((-330131 : ℚ) / 576000000000000)),
    ([4, -1, -5, -2], ((-72647 : ℚ) / 576000000000000)),
    ([6, -4, -5, -2], ((-3349 : ℚ) / 23040000000000)),
    ([6, -2, -5, -2], ((-10507 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf528
