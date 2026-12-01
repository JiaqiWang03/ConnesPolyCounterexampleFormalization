module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf590

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 164 13

def table : RawPoly :=
  [
    ([], ((688417 : ℚ) / 57600000000000)),
    ([-6, -4, 3, -5], ((-194533 : ℚ) / 288000000000000)),
    ([-6, -4, 3, -4], ((-1031 : ℚ) / 7200000000000)),
    ([-6, -4, 3, -2], ((-7069 : ℚ) / 64000000000000)),
    ([-5, -2, 4, -5], ((-73781 : ℚ) / 576000000000000)),
    ([-4, -5, 3, -2], ((-17137 : ℚ) / 192000000000000)),
    ([-4, -4, 3, -4], ((-709357 : ℚ) / 576000000000000)),
    ([-4, -2, 6, -3], ((-394261 : ℚ) / 1152000000000000)),
    ([-4, -2, 6, -1], ((-37303 : ℚ) / 230400000000000)),
    ([1, -6, 2, 4], ((-37303 : ℚ) / 230400000000000)),
    ([1, -4, 3, -5], ((-230909 : ℚ) / 192000000000000)),
    ([2, -5, 3, -2], ((-54979 : ℚ) / 288000000000000)),
    ([2, -4, 3, -5], ((-208073 : ℚ) / 576000000000000)),
    ([2, -3, 4, -5], ((-339517 : ℚ) / 576000000000000)),
    ([2, -3, 4, -3], ((-71951 : ℚ) / 96000000000000)),
    ([2, -3, 4, 6], ((-7069 : ℚ) / 64000000000000)),
    ([2, -3, 5, -2], ((-54979 : ℚ) / 288000000000000)),
    ([2, -3, 5, 4], ((-17137 : ℚ) / 192000000000000)),
    ([3, -6, 2, 4], ((-394261 : ℚ) / 1152000000000000)),
    ([3, -4, 3, -2], ((-71951 : ℚ) / 96000000000000)),
    ([4, -3, 4, 4], ((-709357 : ℚ) / 576000000000000)),
    ([4, -3, 4, 6], ((-1031 : ℚ) / 7200000000000)),
    ([5, -4, 2, 5], ((-73781 : ℚ) / 576000000000000)),
    ([5, -4, 3, -2], ((-339517 : ℚ) / 576000000000000)),
    ([5, -3, 4, -2], ((-208073 : ℚ) / 576000000000000)),
    ([5, -3, 4, -1], ((-230909 : ℚ) / 192000000000000)),
    ([5, -3, 4, 6], ((-194533 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf590
