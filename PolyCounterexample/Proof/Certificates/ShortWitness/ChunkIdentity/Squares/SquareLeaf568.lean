module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf568

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 12 13

def table : RawPoly :=
  [
    ([], ((5557193 : ℚ) / 288000000000000)),
    ([-6, -6, -1, -6], ((-148207 : ℚ) / 288000000000000)),
    ([-6, -4, -1, -6], ((-10481 : ℚ) / 96000000000000)),
    ([-6, -3, -1, -6], ((-623191 : ℚ) / 576000000000000)),
    ([-6, -1, -1, -5], ((-241007 : ℚ) / 192000000000000)),
    ([-6, 2, 4, -1], ((-173029 : ℚ) / 576000000000000)),
    ([-6, 2, 4, 4], ((-288503 : ℚ) / 288000000000000)),
    ([-6, 2, 5, -6], ((-1901 : ℚ) / 38400000000000)),
    ([-6, 2, 5, -4], ((-283357 : ℚ) / 144000000000000)),
    ([-6, 2, 5, 4], ((-49349 : ℚ) / 48000000000000)),
    ([-4, -5, -2, 6], ((-49349 : ℚ) / 48000000000000)),
    ([-4, -4, -2, 6], ((-288503 : ℚ) / 288000000000000)),
    ([-4, -3, -1, -6], ((-314809 : ℚ) / 576000000000000)),
    ([1, -4, -2, 6], ((-173029 : ℚ) / 576000000000000)),
    ([3, -6, -1, -6], ((-118339 : ℚ) / 288000000000000)),
    ([4, -6, -1, -6], ((-64609 : ℚ) / 144000000000000)),
    ([4, -5, -2, 6], ((-283357 : ℚ) / 144000000000000)),
    ([5, -4, -1, -6], ((-67199 : ℚ) / 72000000000000)),
    ([5, 1, 1, 6], ((-241007 : ℚ) / 192000000000000)),
    ([6, -5, -2, 6], ((-1901 : ℚ) / 38400000000000)),
    ([6, 1, 3, 4], ((-314809 : ℚ) / 576000000000000)),
    ([6, 1, 3, 6], ((-623191 : ℚ) / 576000000000000)),
    ([6, 1, 4, -5], ((-67199 : ℚ) / 72000000000000)),
    ([6, 1, 4, 6], ((-10481 : ℚ) / 96000000000000)),
    ([6, 1, 6, -4], ((-64609 : ℚ) / 144000000000000)),
    ([6, 1, 6, -3], ((-118339 : ℚ) / 288000000000000)),
    ([6, 1, 6, 6], ((-148207 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf568
