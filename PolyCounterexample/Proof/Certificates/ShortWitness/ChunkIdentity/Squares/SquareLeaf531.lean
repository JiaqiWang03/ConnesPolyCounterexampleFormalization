module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf531

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares13 191 13

def table : RawPoly :=
  [
    ([], ((4792531 : ℚ) / 576000000000000)),
    ([-5, 1, -5, 1], ((-19001 : ℚ) / 192000000000000)),
    ([-4, -2, -5, 1], ((-161273 : ℚ) / 288000000000000)),
    ([-4, -1, -5, -1], ((-7711 : ℚ) / 36000000000000)),
    ([-4, 1, -5, 1], ((-40099 : ℚ) / 96000000000000)),
    ([-3, -2, -5, 1], ((-151177 : ℚ) / 576000000000000)),
    ([-3, 1, -5, 1], ((-108293 : ℚ) / 576000000000000)),
    ([-2, -2, -5, 1], ((-3277 : ℚ) / 18000000000000)),
    ([-1, 5, -1, -4], ((-20053 : ℚ) / 72000000000000)),
    ([-1, 5, -1, -2], ((-196367 : ℚ) / 384000000000000)),
    ([-1, 5, -1, -1], ((-242267 : ℚ) / 576000000000000)),
    ([-1, 5, -1, 3], ((-108293 : ℚ) / 576000000000000)),
    ([-1, 5, -1, 4], ((-40099 : ℚ) / 96000000000000)),
    ([-1, 5, -1, 5], ((-19001 : ℚ) / 192000000000000)),
    ([-1, 5, 2, -1], ((-306749 : ℚ) / 576000000000000)),
    ([-1, 5, 2, 2], ((-3277 : ℚ) / 18000000000000)),
    ([-1, 5, 2, 3], ((-151177 : ℚ) / 576000000000000)),
    ([-1, 5, 2, 4], ((-161273 : ℚ) / 288000000000000)),
    ([-1, 5, 4, -1], ((-2961 : ℚ) / 12800000000000)),
    ([1, -4, -5, 1], ((-2961 : ℚ) / 12800000000000)),
    ([1, -2, -5, 1], ((-306749 : ℚ) / 576000000000000)),
    ([1, 1, -5, 1], ((-242267 : ℚ) / 576000000000000)),
    ([1, 5, 1, 4], ((-7711 : ℚ) / 36000000000000)),
    ([1, 5, 2, -3], ((-151177 : ℚ) / 576000000000000)),
    ([2, 1, -5, 1], ((-196367 : ℚ) / 384000000000000)),
    ([3, -2, -5, -1], ((-151177 : ℚ) / 576000000000000)),
    ([4, 1, -5, 1], ((-20053 : ℚ) / 72000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf531
