module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf546

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares14 76 13

def table : RawPoly :=
  [
    ([], ((1923227 : ℚ) / 144000000000000)),
    ([-5, 2, -3, -5], ((-4997 : ℚ) / 16000000000000)),
    ([-3, -6, -3, -6], ((-923 : ℚ) / 9600000000000)),
    ([-3, -2, -3, -5], ((-64961 : ℚ) / 64000000000000)),
    ([-3, 1, -3, -5], ((-649961 : ℚ) / 1152000000000000)),
    ([-3, 2, -3, -5], ((-746917 : ℚ) / 576000000000000)),
    ([-2, -6, -3, -6], ((-95777 : ℚ) / 192000000000000)),
    ([-2, -2, -3, -5], ((-37303 : ℚ) / 115200000000000)),
    ([-1, -5, -3, -6], ((-196043 : ℚ) / 576000000000000)),
    ([-1, -5, -2, -2], ((-219281 : ℚ) / 576000000000000)),
    ([1, -2, -3, -5], ((-30017 : ℚ) / 384000000000000)),
    ([2, -1, -3, -5], ((-4153 : ℚ) / 115200000000000)),
    ([2, 2, -3, -5], ((-151723 : ℚ) / 192000000000000)),
    ([2, 2, 5, 1], ((-219281 : ℚ) / 576000000000000)),
    ([4, -5, -3, -5], ((-90751 : ℚ) / 96000000000000)),
    ([5, 3, -2, -2], ((-151723 : ℚ) / 192000000000000)),
    ([5, 3, -2, 3], ((-746917 : ℚ) / 576000000000000)),
    ([5, 3, -2, 5], ((-4997 : ℚ) / 16000000000000)),
    ([5, 3, -1, 3], ((-649961 : ℚ) / 1152000000000000)),
    ([5, 3, 1, -2], ((-4153 : ℚ) / 115200000000000)),
    ([5, 3, 2, -1], ((-30017 : ℚ) / 384000000000000)),
    ([5, 3, 2, 2], ((-37303 : ℚ) / 115200000000000)),
    ([5, 3, 2, 3], ((-64961 : ℚ) / 64000000000000)),
    ([5, 3, 5, -4], ((-90751 : ℚ) / 96000000000000)),
    ([6, 3, 5, 1], ((-196043 : ℚ) / 576000000000000)),
    ([6, 3, 6, 2], ((-95777 : ℚ) / 192000000000000)),
    ([6, 3, 6, 3], ((-923 : ℚ) / 9600000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf546
