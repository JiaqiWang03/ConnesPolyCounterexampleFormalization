module

public import PolyCounterexample.Proof.Normalization.CentralMedian
public import PolyCounterexample.Proof.Normalization.CommonUnitary
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix NormalizationParameters
open scoped BigOperators Matrix.Norms.L2Operator
variable {d m : ℕ} [NeZero d] [NeZero m]

theorem inverse_conjugation_displacement (V : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation V⁻¹ X - X) = hsNorm (V.val * X - X * V.val) := by
  rw [← matrixUnitaryConjugation_hsNorm V, map_sub]
  have hi : matrixUnitaryConjugation V (matrixUnitaryConjugation V⁻¹ X) = X := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv V⁻¹ X
  rw [hi, hsNorm_sub_comm, matrixUnitaryConjugation_sub_hsNorm]

theorem energy_sqrt_of_comm_bound (V : Fin m → UnitaryMatrix d) (X : CMatrix d)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, hsNorm ((V j).val * X - X * (V j).val) ≤ 2 * r) :
    Real.sqrt (matrixMarkovEnergy V X) ≤ r := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hr, ?_⟩
  rw [Spectral.matrixMarkovEnergy_eq_coordinate, matrixCoordinateEnergy]
  have hsum : (∑ j, hsNorm ((V j).val * X - X * (V j).val)^2) ≤ (m : ℝ) * (2*r)^2 := by
    calc
      _ ≤ ∑ _ : Fin m, (2*r)^2 := Finset.sum_le_sum fun j _ =>
        (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mpr (h j)
      _ = _ := by simp
  calc
    _ ≤ lazyMarkovWeight m * ((m : ℝ) * (2*r)^2) :=
      mul_le_mul_of_nonneg_left hsum (lazyMarkovWeight_nonneg m)
    _ = r^2 := by rw [← mul_assoc, lazyMarkovWeight_mul_card]; ring

/-- Concentrate the anchored conditional median near one half using the Markov Poincaré bound. -/
theorem normalization_median_concentration (A B C : StarSubalgebra ℂ (CMatrix d))
    (F : MatrixSubalgebraStarBlocks C)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCA : C ≤ A) (hCZ : C ≤ starSubalgebraCenter A) (V U : Fin m → UnitaryMatrix d)
    (hUC : ∀ j c, c ∈ C → (U j).val * c = c * (U j).val)
    (hVU : ∀ j, hsNorm ((V j).val - (U j).val) ≤ 8 * zeta)
    (hEA : ∀ j, MatrixNearInclusion (matrixUnitaryPullbackAlgebra A (U j)) A nu)
    (hpartition : ∀ z ∈ starSubalgebraCenter A, matrixOpNorm z ≤ 1 →
      hsNorm (matrixTraceProjection B z - matrixTraceProjection C z) ≤ 2 * zeta)
    (hP : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 → hsNorm (X - matrixTraceProjection B X) ≤
      (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + epsilon) :
    hsNorm (matrixAnchoredBoundedScale C A F R hCA - (1/2 : ℂ) • 1) ≤ (2^48)⁻¹ := by
  let X := matrixAnchoredBoundedScale C A F R hCA
  have hnX : matrixOpNorm X ≤ 1 := (matrixAnchoredBoundedScale_spec C A F R hCA).2.2.2
  have hcX : X ∈ starSubalgebraCenter A := anchored_median_mem_center C A F R hCA hCZ
  have hconj (j : Fin m) : hsNorm ((V j).val * X - X * (V j).val) ≤ (2^52)⁻¹ := by
    have hmed := conditional_median_stability C A F R hCA (U j) (hUC j)
      nu_pos.le nu_le_eighth (hEA j)
    have hmed' : hsNorm (matrixUnitaryConjugation (U j)⁻¹ X - X) ≤ 128 * Real.sqrt nu := by
      simpa only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, X] using hmed
    have hp := matrixUnitaryConjugation_sub_le (V j)⁻¹ (U j)⁻¹ X
    rw [inverse_unitary_distance] at hp
    have hb := mul_le_mul_of_nonneg_left hnX
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hsNorm_nonneg ((V j).val - (U j).val)))
    have ht := hsNorm_add_le
      (matrixUnitaryConjugation (V j)⁻¹ X - matrixUnitaryConjugation (U j)⁻¹ X)
      (matrixUnitaryConjugation (U j)⁻¹ X - X)
    rw [sub_add_sub_cancel, inverse_conjugation_displacement] at ht
    have hdist := hVU j
    have hbudget := median_commutation_budget
    nlinarith
  have he : Real.sqrt (matrixMarkovEnergy V X) ≤ (2^53)⁻¹ := by
    apply energy_sqrt_of_comm_bound V X (by positivity)
    intro j
    exact (hconj j).trans (by norm_num)
  have hPX := hP X hnX
  have hpart := hpartition X hcX hnX
  have hex : matrixTraceProjection C X = (1/2 : ℂ) • 1 :=
    matrixAnchoredBoundedScale_expectation C A F R hCA
  rw [hex] at hpart
  have ht := hsNorm_add_le (X - matrixTraceProjection B X) (matrixTraceProjection B X - (1/2 : ℂ) • 1)
  rw [sub_add_sub_cancel] at ht
  have hm := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg k))
  have hb := median_concentration_budget
  change hsNorm (X - (1/2 : ℂ) • 1) ≤ _
  linarith

end PolyCounterexample.Normalization
