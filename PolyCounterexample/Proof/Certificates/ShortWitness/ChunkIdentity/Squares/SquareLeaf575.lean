module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf575

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 62 13

def table : RawPoly :=
  [
    ([], ((9722267 : ℚ) / 576000000000000)),
    ([-6, -6, -1, -1], ((-1733791 : ℚ) / 576000000000000)),
    ([-6, -6, 5, 4], ((-422267 : ℚ) / 576000000000000)),
    ([-5, -5, -1, -1], ((-186923 : ℚ) / 576000000000000)),
    ([-4, -5, -1, -1], ((-59069 : ℚ) / 115200000000000)),
    ([-4, -5, 6, 6], ((-422267 : ℚ) / 576000000000000)),
    ([-4, -2, -1, 3], ((-366347 : ℚ) / 576000000000000)),
    ([-3, -6, -1, -1], ((-253 : ℚ) / 960000000000)),
    ([-3, 1, 2, -5], ((-117247 : ℚ) / 288000000000000)),
    ([-3, 1, 2, 4], ((-366347 : ℚ) / 576000000000000)),
    ([-3, 1, 3, -6], ((-397091 : ℚ) / 576000000000000)),
    ([-3, 1, 3, -5], ((-133433 : ℚ) / 384000000000000)),
    ([-3, 1, 3, -4], ((-39659 : ℚ) / 230400000000000)),
    ([-3, 1, 4, -5], ((-166501 : ℚ) / 1152000000000000)),
    ([1, 1, 4, -5], ((-4051 : ℚ) / 288000000000000)),
    ([1, 1, 5, 4], ((-59069 : ℚ) / 115200000000000)),
    ([1, 1, 5, 5], ((-186923 : ℚ) / 576000000000000)),
    ([1, 1, 6, -5], ((-341213 : ℚ) / 288000000000000)),
    ([1, 1, 6, 3], ((-253 : ℚ) / 960000000000)),
    ([1, 1, 6, 6], ((-1733791 : ℚ) / 576000000000000)),
    ([4, -3, -1, 3], ((-39659 : ℚ) / 230400000000000)),
    ([5, -6, -1, -1], ((-341213 : ℚ) / 288000000000000)),
    ([5, -4, -1, -1], ((-4051 : ℚ) / 288000000000000)),
    ([5, -4, -1, 3], ((-166501 : ℚ) / 1152000000000000)),
    ([5, -3, -1, 3], ((-133433 : ℚ) / 384000000000000)),
    ([5, -2, -1, 3], ((-117247 : ℚ) / 288000000000000)),
    ([6, -3, -1, 3], ((-397091 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf575
