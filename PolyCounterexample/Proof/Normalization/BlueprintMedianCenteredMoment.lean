module

public import PolyCounterexample.Proof.Normalization.BlueprintMedianOverlapWeights
public import ThomGame.Analysis.MatrixStarBlockScalarCoordinates
import Mathlib.Tactic

/-!
# Centered moments for median comparison

The row and column marginals turn the two centered absolute deviations into separate weighted
sums. Weighted Cauchy--Schwarz bounds each sum by its Hilbert--Schmidt norm.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Cauchy--Schwarz for a nonnegative weight of total mass one. -/
theorem weighted_abs_le_of_sum_weights_eq_one {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (D : ℝ) (hw : ∀ i, 0 ≤ w i) (hD : 0 ≤ D)
    (hmass : ∑ i, w i = 1) (hsq : ∑ i, w i * z i ^ 2 = D ^ 2) :
    ∑ i, w i * |z i| ≤ D := by
  have habs : 0 ≤ ∑ i, w i * |z i| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg (z i))
  apply (sq_le_sq₀ habs hD).mp
  have hcs : (∑ i, w i * |z i|) ^ 2 ≤
      (∑ i, w i) * ∑ i, w i * z i ^ 2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ ↦ hw i
    · exact fun i _ ↦ mul_nonneg (hw i) (sq_nonneg (z i))
    · intro i _
      rw [mul_pow, sq_abs]
      ring_nf
      exact le_rfl
  rwa [hmass, hsq, one_mul] at hcs

/-- Use both marginals and weighted Cauchy--Schwarz to bound the two absolute deviations. -/
theorem median_centered_marginal_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (D : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hD : 0 ≤ D) (hmass : ∑ i, ∑ j, w i j = 1)
    (ha : ∑ i, ∑ j, w i j * a i ^ 2 = D ^ 2)
    (hb : ∑ i, ∑ j, w i j * b j ^ 2 = D ^ 2) :
    ∑ i, ∑ j, w i j * (|a i| + |b j|) ≤ 2 * D := by
  let r : ι → ℝ := fun i ↦ ∑ j, w i j
  let c : κ → ℝ := fun j ↦ ∑ i, w i j
  have hr (i : ι) : 0 ≤ r i := Finset.sum_nonneg fun j _ ↦ hw i j
  have hc (j : κ) : 0 ≤ c j := Finset.sum_nonneg fun i _ ↦ hw i j
  have hrmass : ∑ i, r i = 1 := hmass
  have hcmass : ∑ j, c j = 1 := by
    rw [← hmass, Finset.sum_comm]
  have hra : ∑ i, r i * a i ^ 2 = D ^ 2 := by
    rw [← ha]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_mul (Finset.univ : Finset κ) (fun j ↦ w i j) (a i ^ 2)
  have hcb : ∑ j, c j * b j ^ 2 = D ^ 2 := by
    rw [← hb, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_mul (Finset.univ : Finset ι) (fun i ↦ w i j) (b j ^ 2)
  have hleft := weighted_abs_le_of_sum_weights_eq_one r a D hr hD hrmass hra
  have hright := weighted_abs_le_of_sum_weights_eq_one c b D hc hD hcmass hcb
  calc
    ∑ i, ∑ j, w i j * (|a i| + |b j|) =
        (∑ i, r i * |a i|) + ∑ j, c j * |b j| := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_mul (Finset.univ : Finset κ) (fun j ↦ w i j) |a i|).symm
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact (Finset.sum_mul (Finset.univ : Finset ι) (fun i ↦ w i j) |b j|).symm
    _ ≤ D + D := add_le_add hleft hright
    _ = 2 * D := by ring

/-- The overlap weights have total mass one. -/
theorem medianOverlapWeight_total {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) :
    ∑ i, ∑ j, medianOverlapWeight A B P Q i j = 1 := by
  simp only [medianOverlapWeight_row_sum, ← Complex.re_sum, ← normalizedTrace_sum,
    summandProjection_eq_matrixStarBlockSupport, matrixStarBlockSupport_sum,
    normalizedTrace_one, Complex.one_re]

/-- Expand one centered block scalar in the overlap weights with an arbitrary second algebra. -/
theorem hsNorm_centered_matrixStarBlockScalar_sq {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) :
    hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)) ^ 2 =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (a i - 1 / 2) ^ 2 := by
  have h := hsNorm_matrixStarBlockScalar_sub_sq B A Q P (fun _ ↦ (1 / 2 : ℝ)) a
  rw [matrixStarBlockScalar_const] at h
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  rw [h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [medianOverlapWeight_comm]

/-- The two centered absolute deviations are bounded by twice their common Hilbert--Schmidt norm. -/
theorem median_centered_matrix_abs_sum_le {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) (b : Fin Q.count → ℝ)
    (hnorm : hsNorm (matrixStarBlockScalar B Q b - (1 / 2 : ℂ) • (1 : CMatrix d)) =
      hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d))) :
    ∑ i, ∑ j, medianOverlapWeight A B P Q i j *
      (|a i - 1 / 2| + |b j - 1 / 2|) ≤
        2 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)) := by
  apply median_centered_marginal_sum_le _ _ _ _
    (fun i j ↦ medianOverlapWeight_nonneg A B P Q i j) (hsNorm_nonneg _)
    (medianOverlapWeight_total A B P Q)
  · exact (hsNorm_centered_matrixStarBlockScalar_sq A B P Q a).symm
  · rw [← hnorm]
    have hb := hsNorm_centered_matrixStarBlockScalar_sq B A Q P b
    rw [hb, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [medianOverlapWeight_comm]

/-- Inverse unitary conjugation preserves the centered Hilbert--Schmidt norm. -/
theorem hsNorm_unitary_conj_centered {d : ℕ} (U : UnitaryMatrix d) (F : CMatrix d) :
    hsNorm (U.valᴴ * F * U.val - (1 / 2 : ℂ) • (1 : CMatrix d)) =
      hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d)) := by
  have hU : U.valᴴ * U.val = 1 := U.prop.1
  simpa only [map_sub, map_smul, matrixUnitaryConjugation_one,
    matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, mul_one, hU] using
    (matrixUnitaryConjugation_hsNorm U⁻¹ (F - (1 / 2 : ℂ) • (1 : CMatrix d)))

/-- In the unitary-pullback overlap, both centered absolute deviations have the required bound. -/
theorem median_centered_unitary_abs_sum_le {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (a : Fin P.count → ℝ) :
    ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
        (matrixUnitaryPullbackBlocks A U P) i j * (|a i - 1 / 2| + |a j - 1 / 2|) ≤
      2 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)) := by
  apply median_centered_matrix_abs_sum_le
  rw [matrixStarBlockScalar_unitaryPullback]
  exact hsNorm_unitary_conj_centered U (matrixStarBlockScalar A P a)

end PolyCounterexample.Blueprint
