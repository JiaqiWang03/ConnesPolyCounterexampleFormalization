module

public import PolyCounterexample.Proof.Normalization.BlueprintMedianOverlapWeights
import Mathlib.Tactic

/-!
# Vanishing signed first moment for median overlap weights

The row and column marginals identify the weighted signed first moment with a difference
of normalized traces. Unitary conjugation preserves that trace, so the moment vanishes
for a real block scalar and its unitary pullback.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A signed first moment with prescribed row and column marginals is the difference of
the two marginal means. -/
theorem weighted_signed_mean_zero_of_marginals {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (ra : ι → ℝ) (rb : κ → ℝ)
    (hrow : ∀ i, ∑ j, w i j = ra i) (hcol : ∀ j, ∑ i, w i j = rb j)
    (htrace : ∑ j, rb j * b j = ∑ i, ra i * a i) :
    ∑ i, ∑ j, w i j * (b j - a i) = 0 := by
  calc
    _ = (∑ i, ∑ j, w i j * b j) - ∑ i, ∑ j, w i j * a i := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ j, rb j * b j) - ∑ i, ra i * a i := by
      congr 1
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_mul, hcol]
      · apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, hrow]
    _ = 0 := sub_eq_zero.mpr htrace

/-- The signed first moment of two real block scalars under their overlap weights is zero
whenever the scalars have the same real normalized trace. -/
theorem median_weighted_mean_zero {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) (b : Fin Q.count → ℝ)
    (htrace : (normalizedTrace (matrixStarBlockScalar B Q b)).re =
      (normalizedTrace (matrixStarBlockScalar A P a)).re) :
    ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (b j - a i) = 0 := by
  have hA : (normalizedTrace (matrixStarBlockScalar A P a)).re =
      ∑ i, (normalizedTrace (summandProjection A P i)).re * a i := by
    simp only [matrixStarBlockScalar, matrixPartitionScalarSum, normalizedTrace_sum,
      normalizedTrace_smul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [summandProjection_eq_matrixStarBlockSupport]
    ring
  have hB : (normalizedTrace (matrixStarBlockScalar B Q b)).re =
      ∑ j, (normalizedTrace (summandProjection B Q j)).re * b j := by
    simp only [matrixStarBlockScalar, matrixPartitionScalarSum, normalizedTrace_sum,
      normalizedTrace_smul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [summandProjection_eq_matrixStarBlockSupport]
    ring
  refine weighted_signed_mean_zero_of_marginals (medianOverlapWeight A B P Q) a b _ _
    (medianOverlapWeight_row_sum A B P Q) (medianOverlapWeight_column_sum A B P Q) ?_
  rw [← hA, ← hB]
  exact htrace

/-- Unitary conjugation preserves the normalized trace, hence the signed first moment of
a real block scalar and its pullback vanishes under the overlap weights. -/
theorem median_unitary_conj_mean_zero {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (a : Fin P.count → ℝ) :
    ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j * (a j - a i) = 0 := by
  apply median_weighted_mean_zero
  rw [matrixStarBlockScalar_unitaryPullback]
  have h := congrArg Complex.re
    (matrixUnitaryConjugation_trace U⁻¹ (matrixStarBlockScalar A P a))
  simpa only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h

end PolyCounterexample.Blueprint
