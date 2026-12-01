module

public import PolyCounterexample.Proof.Normalization.Parameters
public import ThomGame.Analysis.MatrixUnitaryPullbackBlocks
public import ThomGame.Analysis.MatrixMarkovPerturbation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d]

theorem inverse_unitary_distance (U V : UnitaryMatrix d) :
    hsNorm ((U⁻¹).val - (V⁻¹).val) = hsNorm (U.val - V.val) := by
  rw [Matrix.UnitaryGroup.inv_val, Matrix.UnitaryGroup.inv_val, ← star_sub,
    Matrix.star_eq_conjTranspose, hsNorm_conjTranspose]

/-- Perturb a conjugate near inclusion with an explicit factor-two loss in the unitary error. -/
theorem conjugate_near_perturb (A : StarSubalgebra ℂ (CMatrix d)) (U V : UnitaryMatrix d)
    {η δ : ℝ} (hU : ConjugateNearInclusion A U η) (hUV : hsNorm (V.val - U.val) ≤ δ) :
    ConjugateNearInclusion A V (η + 2 * δ) := by
  intro a ha hna
  let X := matrixUnitaryConjugation U a
  let Y := matrixUnitaryConjugation V a
  have hdist : hsNorm (Y - X) ≤ 2 * δ := by
    have h := matrixUnitaryConjugation_sub_le V U a
    have hb := mul_le_mul_of_nonneg_left hna
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hsNorm_nonneg (V.val - U.val)))
    dsimp only [X, Y]
    nlinarith
  have htri := hsNorm_add_le (Y - X) (X - matrixTraceProjection A X)
  rw [sub_add_sub_cancel] at htri
  have hbest := matrixTraceProjection_bestApproximation A Y (matrixTraceProjection A X)
    (matrixTraceProjection_mem A X)
  have hnear := hU a ha hna
  change hsNorm (X - matrixTraceProjection A X) ≤ η at hnear
  change hsNorm (Y - matrixTraceProjection A Y) ≤ _
  linarith

/-- Convert a conjugate near inclusion into near inclusion of the pulled-back algebra. -/
theorem pullback_near_of_conjugate_near (A : StarSubalgebra ℂ (CMatrix d)) (U : UnitaryMatrix d)
    {η : ℝ} (hU : ConjugateNearInclusion A U⁻¹ η) :
    MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A η := by
  intro X hX hnX
  have ha : matrixUnitaryConjugation U X ∈ A := (matrixUnitaryPullbackHom A U ⟨X, hX⟩).property
  have hna : matrixOpNorm (matrixUnitaryConjugation U X) ≤ 1 := by
    rwa [matrixUnitaryConjugation_matrixOpNorm]
  have h := hU (matrixUnitaryConjugation U X) ha hna
  rw [matrixUnitaryConjugation_inv] at h
  exact ⟨matrixTraceProjection A X, matrixTraceProjection_mem A X, h⟩

theorem conjugate_near_of_reverse_pullback (A : StarSubalgebra ℂ (CMatrix d)) (U : UnitaryMatrix d)
    {η : ℝ} (hrev : MatrixNearInclusion A (matrixUnitaryPullbackAlgebra A U) η) :
    ConjugateNearInclusion A U η := by
  intro a ha hna
  obtain ⟨b, hb, hd⟩ := hrev a ha hna
  have hmem : matrixUnitaryConjugation U b ∈ A := by
    exact (matrixUnitaryPullbackHom A U ⟨b, hb⟩).property
  apply (matrixTraceProjection_bestApproximation A _ _ hmem).trans
  rw [← map_sub, matrixUnitaryConjugation_hsNorm]
  exact hd

end PolyCounterexample.Normalization
