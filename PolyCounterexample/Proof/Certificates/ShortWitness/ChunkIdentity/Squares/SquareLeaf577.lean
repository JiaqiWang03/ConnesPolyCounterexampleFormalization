module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf577

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 75 13

def table : RawPoly :=
  [
    ([], ((239177 : ℚ) / 32000000000000)),
    ([-6, -3, -1, 3], ((-8899 : ℚ) / 57600000000000)),
    ([-5, -3, -1, 3], ((-42637 : ℚ) / 384000000000000)),
    ([-5, 1, 3, 2], ((-1637 : ℚ) / 32000000000000)),
    ([-5, 1, 4, -3], ((-34027 : ℚ) / 144000000000000)),
    ([-4, 1, 3, -4], ((-99683 : ℚ) / 96000000000000)),
    ([-4, 1, 5, -4], ((-30617 : ℚ) / 144000000000000)),
    ([-4, 1, 5, 2], ((-7439 : ℚ) / 48000000000000)),
    ([-4, 1, 6, -5], ((-120209 : ℚ) / 576000000000000)),
    ([-4, 1, 6, 3], ((-169079 : ℚ) / 576000000000000)),
    ([-3, -6, -1, 4], ((-169079 : ℚ) / 576000000000000)),
    ([-3, 1, 3, 1], ((-206729 : ℚ) / 288000000000000)),
    ([-3, 1, 3, 5], ((-42637 : ℚ) / 384000000000000)),
    ([-3, 1, 3, 6], ((-8899 : ℚ) / 57600000000000)),
    ([-3, 1, 4, 1], ((-17621 : ℚ) / 72000000000000)),
    ([-2, -5, -1, 4], ((-7439 : ℚ) / 48000000000000)),
    ([-2, -3, -1, 5], ((-1637 : ℚ) / 32000000000000)),
    ([-2, -3, 1, -6], ((-24499 : ℚ) / 128000000000000)),
    ([-1, -4, -1, 3], ((-17621 : ℚ) / 72000000000000)),
    ([-1, -3, -1, 3], ((-206729 : ℚ) / 288000000000000)),
    ([3, -4, -1, 5], ((-34027 : ℚ) / 144000000000000)),
    ([3, -4, 1, -6], ((-1757 : ℚ) / 14400000000000)),
    ([4, -5, -1, 4], ((-30617 : ℚ) / 144000000000000)),
    ([4, -3, -1, 4], ((-99683 : ℚ) / 96000000000000)),
    ([5, -6, -1, 4], ((-120209 : ℚ) / 576000000000000)),
    ([6, -1, 3, 2], ((-24499 : ℚ) / 128000000000000)),
    ([6, -1, 4, -3], ((-1757 : ℚ) / 14400000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf577
