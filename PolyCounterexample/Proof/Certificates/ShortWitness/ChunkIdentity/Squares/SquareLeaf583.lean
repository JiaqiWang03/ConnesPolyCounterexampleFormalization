module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf583

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 113 13

def table : RawPoly :=
  [
    ([], ((1146661 : ℚ) / 144000000000000)),
    ([-6, -5, 1, 2], ((-339517 : ℚ) / 576000000000000)),
    ([-5, -4, 1, 1], ((-114817 : ℚ) / 576000000000000)),
    ([-5, -3, 1, 1], ((-57863 : ℚ) / 576000000000000)),
    ([-3, -3, 1, -2], ((-71351 : ℚ) / 576000000000000)),
    ([-3, -1, 2, -6], ((-17671 : ℚ) / 192000000000000)),
    ([-3, -1, 6, -4], ((-33877 : ℚ) / 115200000000000)),
    ([-2, -1, 4, -6], ((-68971 : ℚ) / 128000000000000)),
    ([-2, -1, 5, 6], ((-339517 : ℚ) / 576000000000000)),
    ([-2, -1, 6, -4], ((-39157 : ℚ) / 384000000000000)),
    ([-1, -1, 3, 5], ((-57863 : ℚ) / 576000000000000)),
    ([-1, -1, 4, 5], ((-114817 : ℚ) / 576000000000000)),
    ([-1, -1, 5, -4], ((-148801 : ℚ) / 192000000000000)),
    ([-1, -1, 6, -4], ((-32671 : ℚ) / 72000000000000)),
    ([-1, -1, 6, -1], ((-4189 : ℚ) / 38400000000000)),
    ([1, -6, 1, -3], ((-20621 : ℚ) / 64000000000000)),
    ([1, -6, 1, 1], ((-4189 : ℚ) / 38400000000000)),
    ([2, -1, 2, -6], ((-40519 : ℚ) / 144000000000000)),
    ([2, -1, 3, 3], ((-71351 : ℚ) / 576000000000000)),
    ([3, -1, 6, -1], ((-20621 : ℚ) / 64000000000000)),
    ([4, -6, 1, 1], ((-32671 : ℚ) / 72000000000000)),
    ([4, -6, 1, 2], ((-39157 : ℚ) / 384000000000000)),
    ([4, -6, 1, 3], ((-33877 : ℚ) / 115200000000000)),
    ([4, -5, 1, 1], ((-148801 : ℚ) / 192000000000000)),
    ([6, -4, 1, 2], ((-68971 : ℚ) / 128000000000000)),
    ([6, -2, 1, -2], ((-40519 : ℚ) / 144000000000000)),
    ([6, -2, 1, 3], ((-17671 : ℚ) / 192000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf583
