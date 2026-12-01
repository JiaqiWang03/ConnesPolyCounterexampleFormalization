module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf578

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 88 13

def table : RawPoly :=
  [
    ([], ((205517 : ℚ) / 19200000000000)),
    ([-6, -4, 1, -6], ((-29663 : ℚ) / 576000000000000)),
    ([-6, -3, 1, -6], ((-627571 : ℚ) / 1152000000000000)),
    ([-5, -3, 1, -6], ((-58441 : ℚ) / 288000000000000)),
    ([-5, -3, 1, -5], ((-152603 : ℚ) / 288000000000000)),
    ([-5, -2, 1, -5], ((-262919 : ℚ) / 576000000000000)),
    ([-4, -6, 1, -6], ((-199111 : ℚ) / 576000000000000)),
    ([-2, -6, 1, -6], ((-155819 : ℚ) / 115200000000000)),
    ([-2, -5, 1, -5], ((-5767 : ℚ) / 96000000000000)),
    ([1, -4, 1, -6], ((-599 : ℚ) / 57600000000000)),
    ([3, -2, 1, -5], ((-76327 : ℚ) / 192000000000000)),
    ([4, -6, 1, -6], ((-28543 : ℚ) / 28800000000000)),
    ([4, -3, 1, -5], ((-14027 : ℚ) / 128000000000000)),
    ([4, -2, 1, -5], ((-19171 : ℚ) / 64000000000000)),
    ([5, -1, 2, -4], ((-19171 : ℚ) / 64000000000000)),
    ([5, -1, 2, -3], ((-76327 : ℚ) / 192000000000000)),
    ([5, -1, 2, 5], ((-262919 : ℚ) / 576000000000000)),
    ([5, -1, 3, -4], ((-14027 : ℚ) / 128000000000000)),
    ([5, -1, 3, 5], ((-152603 : ℚ) / 288000000000000)),
    ([5, -1, 5, 2], ((-5767 : ℚ) / 96000000000000)),
    ([6, -1, 3, 5], ((-58441 : ℚ) / 288000000000000)),
    ([6, -1, 3, 6], ((-627571 : ℚ) / 1152000000000000)),
    ([6, -1, 4, -1], ((-599 : ℚ) / 57600000000000)),
    ([6, -1, 4, 6], ((-29663 : ℚ) / 576000000000000)),
    ([6, -1, 6, -4], ((-28543 : ℚ) / 28800000000000)),
    ([6, -1, 6, 2], ((-155819 : ℚ) / 115200000000000)),
    ([6, -1, 6, 4], ((-199111 : ℚ) / 576000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf578
