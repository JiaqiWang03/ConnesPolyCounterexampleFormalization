module

public import PolyCounterexample.Proof.Normalization.MedianConcentration
public import PolyCounterexample.Proof.Normalization.StableConcentration
public import PolyCounterexample.Proof.Normalization.ReverseInclusion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix NormalizationParameters
open scoped Matrix.Norms.L2Operator

/-- Assemble the concentration, transport, and reverse-inclusion estimates into Theorem 4.7. -/
theorem quantitative_normalization : QuantitativeNormalization := by
  intro d m hd hm A B V hP hcomm hV
  obtain ⟨C, hCZ, hpartition⟩ := central_partition_estimate d A B zeta zeta_pos zeta_lt_one
    (fun z hz hnz => normalization_center_bound A B V hP hcomm hV z hz hnz)
  have hCA : C ≤ A := hCZ.trans (starSubalgebraCenter_le A)
  have hunit (j : Fin m) := exists_normalization_common_unitary A B C hCZ hpartition (V j)
    (fun b hb hn => hcomm b hb hn j) (hV j)
  choose U hUC hVU hEA using hunit
  obtain ⟨F⟩ := exists_matrixSubalgebraStarBlocks C
  obtain ⟨R⟩ := exists_matrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d)))
  have hmedian := normalization_median_concentration A B C F R hCA hCZ V U hUC hVU hEA hpartition hP
  let X := matrixAnchoredBoundedScale C A F R hCA
  let s := matrixAnchoredScaleCoefficients C A F R hCA
  have hs : ∀ i, 0 < s i := matrixAnchoredScaleCoefficients_pos C A F R hCA
  intro j
  let E := matrixUnitaryPullbackAlgebra A (U j)
  let P := matrixUnitaryPullbackBlocks A (U j) (matrixSubalgebraComplementaryBlocks A R)
  have hCE : C ≤ E := matrixUnitaryPullback_contains_common A (U j) C hCA (hUC j)
  obtain ⟨S⟩ := exists_matrixThomSpectralData A E C hCA hCE nu_pos.le (hEA j)
  have hsource := source_scale_transport_bound S P hCE F s hs nu_pos.le (hEA j)
  have htarget := target_scale_transport_bound S R hCE F s hs hCA nu_pos.le
  have hconj := matrixAnchoredBoundedScale_pullback C A F R hCA (U j) (hUC j)
  change matrixBoundedScale (matrixSubalgebraScale E P) (matrixStarBlockScalar C F s) =
    (U j).valᴴ * X * (U j).val at hconj
  rw [hconj] at hsource
  have hconjmed : hsNorm ((U j).valᴴ * X * (U j).val - (1/2 : ℂ) • 1) ≤ (2^48)⁻¹ := by
    have hid : (U j).valᴴ * X * (U j).val - (1/2 : ℂ) • 1 =
        matrixUnitaryConjugation (U j)⁻¹ (X - (1/2 : ℂ) • 1) := by
      simp only [map_sub, map_smul, matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have hu : (U j).valᴴ * (U j).val = 1 := (U j).prop.1
      rw [Matrix.mul_one, hu]
    rw [hid, matrixUnitaryConjugation_hsNorm]
    exact hmedian
  have hsrc := stable_half_concentration S nu_pos.le _ _ hsource hconjmed
  have htgt := stable_half_concentration S nu_pos.le _ _ htarget hmedian
  have hsrc' : rectHSNorm d
      (matrixBoundedScale (S.retainedSourceScale P) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1) ≤ (2^47)⁻¹ := by
    linarith [nu_pos, corrected_concentration_budget]
  have htgt' : rectHSNorm d
      (matrixBoundedScale (S.retainedTargetScale R) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1) ≤ (2^47)⁻¹ := by
    linarith [nu_pos, corrected_concentration_budget]
  have hrev := relative_reverse_inclusion S P R hCE F s hs nu_pos.le nu_le_eighth (hEA j)
    (show 0 ≤ (2^47 : ℝ)⁻¹ by positivity) hsrc' htgt'
  have hnear := conjugate_near_of_reverse_pullback A (U j) hrev
  have hfinal := conjugate_near_perturb A (U j) (V j) (δ := 8 * zeta) hnear (hVU j)
  intro a ha hna
  exact (hfinal a ha hna).trans (by have h := final_error_budget.le; linarith)

end PolyCounterexample.Normalization
