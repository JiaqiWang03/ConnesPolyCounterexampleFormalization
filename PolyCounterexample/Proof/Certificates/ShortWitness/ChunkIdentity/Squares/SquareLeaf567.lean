module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf567

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 0 12

def table : RawPoly :=
  [
    ([], ((7358861 : ℚ) / 576000000000000)),
    ([-6, -5, -2, 5], ((-37181 : ℚ) / 57600000000000)),
    ([-6, 2, 1, -5], ((-196367 : ℚ) / 384000000000000)),
    ([-6, 2, 1, 2], ((-90751 : ℚ) / 192000000000000)),
    ([-6, 2, 1, 3], ((-29833 : ℚ) / 230400000000000)),
    ([-6, 2, 3, -1], ((-36997 : ℚ) / 96000000000000)),
    ([-6, 2, 4, -6], ((-6019 : ℚ) / 64000000000000)),
    ([-5, 2, 5, 6], ((-37181 : ℚ) / 57600000000000)),
    ([-5, 2, 6, -5], ((-8849 : ℚ) / 23040000000000)),
    ([-5, 2, 6, -4], ((-104171 : ℚ) / 1152000000000000)),
    ([-5, 2, 6, -3], ((-241631 : ℚ) / 576000000000000)),
    ([-5, 2, 6, 3], ((-889459 : ℚ) / 576000000000000)),
    ([-3, -6, -2, 5], ((-889459 : ℚ) / 576000000000000)),
    ([-3, -6, 1, 2], ((-5531 : ℚ) / 6000000000000)),
    ([-3, -1, -2, 6], ((-29833 : ℚ) / 230400000000000)),
    ([-2, -1, -2, 6], ((-90751 : ℚ) / 192000000000000)),
    ([-2, -1, 6, -3], ((-90941 : ℚ) / 115200000000000)),
    ([-2, -1, 6, 3], ((-5531 : ℚ) / 6000000000000)),
    ([1, -3, -2, 6], ((-36997 : ℚ) / 96000000000000)),
    ([3, -6, -2, 5], ((-241631 : ℚ) / 576000000000000)),
    ([3, -6, 1, 2], ((-90941 : ℚ) / 115200000000000)),
    ([4, -6, -2, 5], ((-104171 : ℚ) / 1152000000000000)),
    ([5, -6, -2, 5], ((-8849 : ℚ) / 23040000000000)),
    ([5, -1, -2, 6], ((-196367 : ℚ) / 384000000000000)),
    ([6, -4, -2, 6], ((-6019 : ℚ) / 64000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf567
