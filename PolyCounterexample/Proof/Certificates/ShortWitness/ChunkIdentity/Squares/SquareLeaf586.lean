module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf586

open PolyCounterexample.Blueprint.ShortWitness

def input : List RawSquare :=
  slice squares15 139 13

def table : RawPoly :=
  [
    ([], ((876571 : ℚ) / 72000000000000)),
    ([-6, -6, 2, -6], ((-19193 : ℚ) / 144000000000000)),
    ([-6, -6, 4, -6], ((-112579 : ℚ) / 192000000000000)),
    ([-6, -4, 2, -4], ((-60629 : ℚ) / 192000000000000)),
    ([-5, -4, 2, -4], ((-84619 : ℚ) / 576000000000000)),
    ([-5, -3, 2, -5], ((-8849 : ℚ) / 23040000000000)),
    ([-4, -6, 2, -5], ((-46951 : ℚ) / 576000000000000)),
    ([-4, -3, 2, -5], ((-51451 : ℚ) / 144000000000000)),
    ([2, -6, 2, -6], ((-7277 : ℚ) / 16000000000000)),
    ([3, -6, 2, -6], ((-715757 : ℚ) / 576000000000000)),
    ([4, -2, 4, -6], ((-422267 : ℚ) / 576000000000000)),
    ([4, -2, 4, 5], ((-84619 : ℚ) / 576000000000000)),
    ([4, -2, 4, 6], ((-60629 : ℚ) / 192000000000000)),
    ([4, -2, 5, -6], ((-5723 : ℚ) / 32000000000000)),
    ([5, -6, 2, -6], ((-31711 : ℚ) / 36000000000000)),
    ([5, -2, 3, 4], ((-51451 : ℚ) / 144000000000000)),
    ([5, -2, 3, 5], ((-8849 : ℚ) / 23040000000000)),
    ([5, -2, 4, -6], ((-340903 : ℚ) / 576000000000000)),
    ([5, -2, 6, 4], ((-46951 : ℚ) / 576000000000000)),
    ([6, -5, 2, -4], ((-5723 : ℚ) / 32000000000000)),
    ([6, -4, 2, -5], ((-340903 : ℚ) / 576000000000000)),
    ([6, -4, 2, -4], ((-422267 : ℚ) / 576000000000000)),
    ([6, -4, 6, 6], ((-112579 : ℚ) / 192000000000000)),
    ([6, -2, 6, -5], ((-31711 : ℚ) / 36000000000000)),
    ([6, -2, 6, -3], ((-715757 : ℚ) / 576000000000000)),
    ([6, -2, 6, -2], ((-7277 : ℚ) / 16000000000000)),
    ([6, -2, 6, 6], ((-19193 : ℚ) / 144000000000000))]

theorem table_eq : RawPoly.balancedSum 0 (input.map RawPoly.weightedSquare) = table := by
  decide +kernel

theorem eval_table : table.eval = (input.map RawSquare.semantics).sum := by
  rw [← table_eq, RawPoly.eval_balancedSum, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun q _ ↦ RawSquare.square_semantics q)

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf586
