module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf559

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 165 13

def table : RawPoly :=
  [
    ([], ((58751 : ℚ) / 3600000000000)),
    ([-5, -5, -2, -5], ((-39937 : ℚ) / 115200000000000)),
    ([-5, -4, -2, -5], ((-484673 : ℚ) / 576000000000000)),
    ([-5, -4, -2, -3], ((-425107 : ℚ) / 576000000000000)),
    ([-4, -4, -2, -4], ((-3053 : ℚ) / 9000000000000)),
    ([-3, -6, -2, -6], ((-189497 : ℚ) / 576000000000000)),
    ([-2, -2, -2, -5], ((-1613 : ℚ) / 2560000000000)),
    ([-1, -5, -2, -5], ((-94747 : ℚ) / 144000000000000)),
    ([-1, -5, -2, -3], ((-13921 : ℚ) / 14400000000000)),
    ([1, -4, -2, -4], ((-29323 : ℚ) / 64000000000000)),
    ([3, -4, -2, -5], ((-2341 : ℚ) / 2560000000000)),
    ([3, 2, 4, 5], ((-425107 : ℚ) / 576000000000000)),
    ([3, 2, 5, 1], ((-13921 : ℚ) / 14400000000000)),
    ([4, 2, 4, -6], ((-558103 : ℚ) / 576000000000000)),
    ([4, 2, 4, -1], ((-29323 : ℚ) / 64000000000000)),
    ([4, 2, 4, 4], ((-3053 : ℚ) / 9000000000000)),
    ([5, 2, 2, -6], ((-46897 : ℚ) / 57600000000000)),
    ([5, 2, 2, 2], ((-1613 : ℚ) / 2560000000000)),
    ([5, 2, 3, -6], ((-7439 : ℚ) / 48000000000000)),
    ([5, 2, 4, -3], ((-2341 : ℚ) / 2560000000000)),
    ([5, 2, 4, 5], ((-484673 : ℚ) / 576000000000000)),
    ([5, 2, 5, 1], ((-94747 : ℚ) / 144000000000000)),
    ([5, 2, 5, 5], ((-39937 : ℚ) / 115200000000000)),
    ([6, -4, -2, -4], ((-558103 : ℚ) / 576000000000000)),
    ([6, -3, -2, -5], ((-7439 : ℚ) / 48000000000000)),
    ([6, -2, -2, -5], ((-46897 : ℚ) / 57600000000000)),
    ([6, 2, 6, 3], ((-189497 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf559
