module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf527

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 153 12

def table : RawPoly :=
  [
    ([], ((158867 : ℚ) / 18000000000000)),
    ([-5, 2, -5, -5], ((-99487 : ℚ) / 1152000000000000)),
    ([-5, 4, -5, -5], ((-7439 : ℚ) / 18000000000000)),
    ([-5, 4, -1, 4], ((-11833 : ℚ) / 144000000000000)),
    ([-4, -6, -5, -4], ((-21497 : ℚ) / 19200000000000)),
    ([-4, 1, -5, -5], ((-37 : ℚ) / 28800000000000)),
    ([-4, 1, -4, 5], ((-11833 : ℚ) / 144000000000000)),
    ([-3, -6, -5, -4], ((-8209 : ℚ) / 230400000000000)),
    ([-3, 2, -5, -5], ((-256169 : ℚ) / 576000000000000)),
    ([-2, -6, -5, -5], ((-126451 : ℚ) / 192000000000000)),
    ([-1, -5, -5, -4], ((-77 : ℚ) / 144000000000)),
    ([-1, -1, -5, -4], ((-1557 : ℚ) / 12800000000000)),
    ([2, -5, -5, -4], ((-29057 : ℚ) / 192000000000000)),
    ([2, 2, -5, -5], ((-923 : ℚ) / 1600000000000)),
    ([4, 1, -5, -5], ((-17923 : ℚ) / 96000000000000)),
    ([4, 5, 1, 1], ((-1557 : ℚ) / 12800000000000)),
    ([4, 5, 5, -2], ((-29057 : ℚ) / 192000000000000)),
    ([4, 5, 5, 1], ((-77 : ℚ) / 144000000000)),
    ([4, 5, 6, 3], ((-8209 : ℚ) / 230400000000000)),
    ([4, 5, 6, 4], ((-21497 : ℚ) / 19200000000000)),
    ([5, 5, -4, 5], ((-7439 : ℚ) / 18000000000000)),
    ([5, 5, -2, -2], ((-923 : ℚ) / 1600000000000)),
    ([5, 5, -2, 3], ((-256169 : ℚ) / 576000000000000)),
    ([5, 5, -2, 5], ((-99487 : ℚ) / 1152000000000000)),
    ([5, 5, -1, -4], ((-17923 : ℚ) / 96000000000000)),
    ([5, 5, -1, 4], ((-37 : ℚ) / 28800000000000)),
    ([5, 5, 6, 2], ((-126451 : ℚ) / 192000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf527
