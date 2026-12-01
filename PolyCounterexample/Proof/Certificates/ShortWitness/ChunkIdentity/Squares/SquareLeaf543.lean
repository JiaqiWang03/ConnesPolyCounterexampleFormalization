module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf543

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 51 12

def table : RawPoly :=
  [
    ([], ((753059 : ℚ) / 72000000000000)),
    ([-6, -6, -4, 5], ((-17399 : ℚ) / 115200000000000)),
    ([-6, -6, -3, -3], ((-18349 : ℚ) / 72000000000000)),
    ([-5, 4, -1, -5], ((-278293 : ℚ) / 576000000000000)),
    ([-5, 4, -1, -1], ((-6239 : ℚ) / 576000000000000)),
    ([-5, 4, 1, -6], ((-1869 : ℚ) / 16000000000000)),
    ([-5, 4, 1, 3], ((-113437 : ℚ) / 192000000000000)),
    ([-5, 4, 1, 4], ((-225637 : ℚ) / 192000000000000)),
    ([-5, 4, 3, 1], ((-2251 : ℚ) / 76800000000000)),
    ([-5, 4, 6, -3], ((-23791 : ℚ) / 576000000000000)),
    ([-5, 4, 6, -1], ((-357883 : ℚ) / 576000000000000)),
    ([-5, 4, 6, 2], ((-7889 : ℚ) / 6400000000000)),
    ([-5, 4, 6, 3], ((-144037 : ℚ) / 1152000000000000)),
    ([-5, 4, 6, 6], ((-17399 : ℚ) / 115200000000000)),
    ([-4, -1, -4, 5], ((-225637 : ℚ) / 192000000000000)),
    ([-3, -6, -4, 5], ((-144037 : ℚ) / 1152000000000000)),
    ([-3, -1, -4, 5], ((-113437 : ℚ) / 192000000000000)),
    ([-2, -6, -4, 5], ((-7889 : ℚ) / 6400000000000)),
    ([-1, -3, -4, 5], ((-2251 : ℚ) / 76800000000000)),
    ([-1, -3, -1, -5], ((-114413 : ℚ) / 288000000000000)),
    ([1, -6, -4, 5], ((-357883 : ℚ) / 576000000000000)),
    ([1, 1, -4, 5], ((-6239 : ℚ) / 576000000000000)),
    ([3, -6, -4, 5], ((-23791 : ℚ) / 576000000000000)),
    ([3, 3, 6, 6], ((-18349 : ℚ) / 72000000000000)),
    ([5, 1, -4, 5], ((-278293 : ℚ) / 576000000000000)),
    ([5, 1, 3, 1], ((-114413 : ℚ) / 288000000000000)),
    ([6, -1, -4, 5], ((-1869 : ℚ) / 16000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf543
