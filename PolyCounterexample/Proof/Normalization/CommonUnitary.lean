module

public import PolyCounterexample.Proof.Normalization.CentralPartition
public import PolyCounterexample.Proof.Normalization.ConjugatePerturbation
public import PolyCounterexample.Proof.Normalization.UnitaryCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
set_option exponentiation.threshold 4096

namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix NormalizationParameters
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d]

/-- Choose one nearby unitary that commutes with the central partition algebra. -/
theorem exists_normalization_common_unitary (A B C : StarSubalgebra ℂ (CMatrix d))
    (hCZ : C ≤ starSubalgebraCenter A)
    (hpartition : ∀ z ∈ starSubalgebraCenter A, matrixOpNorm z ≤ 1 →
      hsNorm (matrixTraceProjection B z - matrixTraceProjection C z) ≤ 2 * zeta)
    (V : UnitaryMatrix d)
    (hcomm : ∀ b ∈ B, matrixOpNorm b ≤ 1 → hsNorm (V.val * b - b * V.val) ≤ epsilon)
    (hnear : ConjugateNearInclusion A V⁻¹ eta) :
    ∃ U : UnitaryMatrix d,
      (∀ c ∈ C, U.val * c = c * U.val) ∧
      hsNorm (V.val - U.val) ≤ 8 * zeta ∧
      MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A nu := by
  have hεζ : epsilon ≤ zeta := by norm_num [epsilon, zeta]
  have hCcomm : ∀ c ∈ C, matrixOpNorm c ≤ 1 → hsNorm (V.val * c - c * V.val) ≤ 5 * zeta := by
    intro c hc hnc
    let b := matrixTraceProjection B c
    have hb : matrixOpNorm b ≤ 1 := (matrixTraceProjection_matrixOpNorm_le B c).trans hnc
    have hd := hpartition c (hCZ hc) hnc
    rw [matrixTraceProjection_eq_self C c hc, hsNorm_sub_comm] at hd
    have he := contraction_commutator_bound V.val (c - b) (matrixOpNorm_unitary_le V)
    have hm := hcomm b (matrixTraceProjection_mem B c) hb
    have hi : V.val * c - c * V.val = (V.val * b - b * V.val) +
        (V.val * (c - b) - (c - b) * V.val) := by noncomm_ring
    rw [hi]
    have ht := hsNorm_add_le (V.val * b - b * V.val) (V.val * (c - b) - (c - b) * V.val)
    change hsNorm (c - b) ≤ 2 * zeta at hd
    linarith
  obtain ⟨U, hU, hd⟩ := exists_unitary_in_commutant_close C V
    (show 0 ≤ 5 * zeta by have := zeta_pos; positivity) hCcomm
  have hdist : hsNorm (V.val - U.val) ≤ 8 * zeta := by
    have hsqrt : Real.sqrt 2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 5 * zeta by have := zeta_pos; positivity)
    linarith [zeta_pos]
  refine ⟨U, ?_, hdist, ?_⟩
  · intro c hc
    exact ((mem_matrixSubalgebraCommutant_iff C U.val).mp hU c hc).symm
  · have hpert := conjugate_near_perturb A V⁻¹ U⁻¹ (δ := 8 * zeta) hnear (by
      rw [inverse_unitary_distance, hsNorm_sub_comm]
      exact hdist)
    have hnear' : ConjugateNearInclusion A U⁻¹ nu := by
      intro a ha hn
      exact (hpert a ha hn).trans (by convert corrected_inclusion_budget using 1 <;> ring)
    exact pullback_near_of_conjugate_near A U hnear'

end PolyCounterexample.Normalization
