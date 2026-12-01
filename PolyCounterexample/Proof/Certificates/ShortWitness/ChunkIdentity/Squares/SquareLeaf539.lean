module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf539

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 25 13

def table : RawPoly :=
  [
    ([], ((5849101 : ℚ) / 576000000000000)),
    ([-6, -6, -5, 4], ((-558103 : ℚ) / 576000000000000)),
    ([-6, -5, -4, -5], ((-68257 : ℚ) / 115200000000000)),
    ([-6, -4, -4, -5], ((-3659 : ℚ) / 23040000000000)),
    ([-6, -1, -4, -6], ((-147607 : ℚ) / 576000000000000)),
    ([-5, -1, -4, -6], ((-174853 : ℚ) / 576000000000000)),
    ([-5, 1, -4, -6], ((-16081 : ℚ) / 96000000000000)),
    ([-4, 5, 6, 6], ((-558103 : ℚ) / 576000000000000)),
    ([-3, 1, -4, -6], ((-24499 : ℚ) / 128000000000000)),
    ([-2, -5, -4, -6], ((-73139 : ℚ) / 288000000000000)),
    ([1, -5, -4, -5], ((-13873 : ℚ) / 288000000000000)),
    ([2, -6, -4, -5], ((-7889 : ℚ) / 6400000000000)),
    ([2, -5, -4, -6], ((-22447 : ℚ) / 96000000000000)),
    ([3, 1, -4, -4], ((-18629 : ℚ) / 64000000000000)),
    ([4, 4, -1, -3], ((-18629 : ℚ) / 64000000000000)),
    ([5, -1, -4, -6], ((-218119 : ℚ) / 576000000000000)),
    ([5, 4, 4, 6], ((-3659 : ℚ) / 23040000000000)),
    ([5, 4, 5, -1], ((-13873 : ℚ) / 288000000000000)),
    ([5, 4, 5, 6], ((-68257 : ℚ) / 115200000000000)),
    ([5, 4, 6, -2], ((-7889 : ℚ) / 6400000000000)),
    ([6, 4, -1, 3], ((-24499 : ℚ) / 128000000000000)),
    ([6, 4, -1, 5], ((-16081 : ℚ) / 96000000000000)),
    ([6, 4, 1, -5], ((-218119 : ℚ) / 576000000000000)),
    ([6, 4, 1, 5], ((-174853 : ℚ) / 576000000000000)),
    ([6, 4, 1, 6], ((-147607 : ℚ) / 576000000000000)),
    ([6, 4, 5, -2], ((-22447 : ℚ) / 96000000000000)),
    ([6, 4, 5, 2], ((-73139 : ℚ) / 288000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf539
