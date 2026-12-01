module

public import PolyCounterexample.Proof.Spectral.BlockCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The last pinching, doubling and refinement step of the revised block lemma. -/
theorem blueprint_block_correction {d : ℕ} [NeZero d] {U : Fin 375 → UnitaryMatrix d}
    {α γ a b t : ℝ} (D : OrthogonalFamilyData U (1 / 192) α γ a b)
    (hE : D.energySum ≤ 512 * t^4) (hγ : γ ≤ t^4)
    (hbad : matrixTraceReal d (D.partition none) ≤ 12 * t^4) :
    ∃ T : Fin (375 + 375) → UnitaryMatrix d,
      Nonempty (MatrixScalarGapPartition T ((2 : ℝ)^44)⁻¹) ∧
      (∑ j, hsNorm ((T j).val - (Fin.append U U j).val)^2) ≤ 2^83 * t^4 := by
  obtain ⟨W, hWred, hWdist⟩ := D.exists_reducing_tuple
  let ξ := D.blockError W
  have hsum := D.blockError_sum_le W (by norm_num) hWdist
  obtain ⟨E, T, hEproj, horth, hone, _, hred, hidentity, _, _, _, hdist, hgap⟩ :=
    exists_matrixPartition_ALT_lemma4_2 W D.partition D.partition_projection
      D.partition_orthogonal D.partition_sum hWred (show (0 : ℝ) < (1/192)/1024 by norm_num)
      ξ (D.blockError_nonneg W)
      (fun i q hp hle hr ↦ D.reducing_half_expansion W (by norm_num) (by norm_num) i hp hle hr)
  obtain ⟨Q, _⟩ := exists_matrixScalarGapPartition_refinement T ((2 : ℝ)^44)⁻¹
    E hEproj horth hone hred hidentity (fun i hi X hl hr ↦
      (mul_le_mul_of_nonneg_right (by norm_num : ((2 : ℝ)^44)⁻¹ ≤ ((1/192)/1024)^2/256)
        (sq_nonneg _)).trans (hgap i hi X hl hr))
  refine ⟨T, ⟨Q⟩, ?_⟩
  have hd := doubled_tuple_perturbation U W T
  change ∑ i, ξ i ≤ _ at hsum
  norm_num only [Nat.cast_ofNat] at hdist hWdist
  norm_num at hsum hdist ⊢
  linarith only [hd, hsum, hdist, hWdist, hE, hγ, hbad, show 0 ≤ t^4 by positivity]

end PolyCounterexample.Spectral
