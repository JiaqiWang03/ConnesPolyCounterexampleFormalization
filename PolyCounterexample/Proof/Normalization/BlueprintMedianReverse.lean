module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarNear
public import PolyCounterexample.Proof.Normalization.BlueprintHaarOverlap
public import PolyCounterexample.Proof.Normalization.BlueprintHaarProbability
public import PolyCounterexample.Proof.Normalization.BlueprintMedianOverlapWeights
public import PolyCounterexample.Proof.Normalization.BlueprintMedianSums
import Mathlib.Tactic

/-!
# Reverse near inclusion from median concentration

The directed Haar defects share the same overlap coefficients.  On cells of positive
weight, a common central median turns the reverse coefficient defect into centered
median deviations.  Summing the center estimate and applying the uniform Haar bound
gives the reverse near inclusion with constant `2 * sqrt (ν^2 + 8 * D)`.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The reverse sum estimate when the common-median formulas are supplied on positive
overlap cells.  Zero-weight cells make no contribution and need no central atom. -/
theorem median_reverse_sum_of_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w c : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) (t : ι → κ → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (ν D : ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : ∀ i j, 0 < t i j)
    (hw : ∀ i j, 0 ≤ w i j) (hc : ∀ i j, 0 ≤ c i j)
    (hcy : ∀ i j, c i j ≤ w i j * y j)
    (ha : ∀ i j, 0 < w i j → a i = x i / (x i + t i j))
    (hb : ∀ i j, 0 < w i j → b j = y j / (y j + t i j))
    (hforward : ∑ i, ∑ j, (w i j - c i j / y j) ≤ ν ^ 2)
    (hcenter : ∑ i, ∑ j, w i j * (|a i - 1 / 2| + |b j - 1 / 2|) ≤ 2 * D) :
    ∑ i, ∑ j, (w i j - c i j / x i) ≤ ν ^ 2 + 8 * D := by
  have hpoint (i : ι) (j : κ) :
      w i j - c i j / x i ≤ w i j - c i j / y j +
        4 * w i j * (|a i - 1 / 2| + |b j - 1 / 2|) := by
    by_cases hw0 : w i j = 0
    · have hc0 : c i j = 0 := by
        apply le_antisymm _ (hc i j)
        simpa only [hw0, zero_mul] using hcy i j
      simp [hw0, hc0]
    · have hwpos : 0 < w i j := lt_of_le_of_ne (hw i j) (Ne.symm hw0)
      rw [ha i j hwpos, hb i j hwpos]
      exact median_reverse_defect (x i) (y j) (t i j) (w i j) (c i j)
        (hx i) (hy j) (ht i j) (hw i j) (hc i j) (hcy i j)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint i j
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hsum
  linarith

/-- Reverse near inclusion for two real block scalars satisfying the common-median
formula on every positive overlap cell. -/
theorem median_reverse_near_of_common_median {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d))
    (P : MatrixSubalgebraStarBlocks A) (Q : MatrixSubalgebraStarBlocks B)
    (t : Fin P.count → Fin Q.count → ℝ)
    (a : Fin P.count → ℝ) (b : Fin Q.count → ℝ) (ν : ℝ)
    (ht : ∀ i j, 0 < t i j)
    (ha : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      a i = summandScale A P i / (summandScale A P i + t i j))
    (hb : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      b j = summandScale B Q j / (summandScale B Q j + t i j))
    (hnear : MatrixNearInclusion B A ν)
    (hcenter : ∑ i, ∑ j, medianOverlapWeight A B P Q i j *
      (|a i - 1 / 2| + |b j - 1 / 2|) ≤
        2 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d))) :
    MatrixNearInclusion A B
      (2 * Real.sqrt (ν ^ 2 +
        8 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)))) := by
  borelize ↥(unitary A)
  borelize ↥(unitary B)
  obtain ⟨μA, hμA, hμAinv⟩ := exists_unitary_haar_probability A
  obtain ⟨μB, hμB, hμBinv⟩ := exists_unitary_haar_probability B
  have hoverlap := blueprint_haar_overlap d A B P Q μA μB hμA hμAinv hμB hμBinv
  obtain ⟨c, hc, hforward_eq, hreverse_eq⟩ := hoverlap.1
  have hforward : ∑ i, ∑ j, (medianOverlapWeight A B P Q i j -
      c i j / summandScale B Q j) ≤ ν ^ 2 := by
    have hdefect := haarDefect_le_sq_of_near B A μB hnear
    rw [hforward_eq] at hdefect
    simpa only [medianOverlapWeight] using hdefect
  have hreverse : ∑ i, ∑ j, (medianOverlapWeight A B P Q i j -
      c i j / summandScale A P i) ≤ ν ^ 2 +
        8 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)) :=
    median_reverse_sum_of_pos _ _ _ _ _ _ _ _ _
      (matrixSubalgebraScale_coefficient_pos A P)
      (matrixSubalgebraScale_coefficient_pos B Q) ht
      (medianOverlapWeight_nonneg A B P Q) (fun i j => (hc i j).1)
      (fun i j => (hc i j).2.trans (mul_le_mul_of_nonneg_left
        (min_le_right _ _) (medianOverlapWeight_nonneg A B P Q i j)))
      ha hb hforward hcenter
  have huniform := (blueprint_haar_overlap d B A Q P μB μA hμB hμBinv hμA hμAinv).2
  intro X hXA hXnorm
  refine ⟨matrixTraceProjection B X, matrixTraceProjection_mem B X, ?_⟩
  calc
    hsNorm (X - matrixTraceProjection B X) ≤
        2 * Real.sqrt (haarDefect A B μA) := huniform X hXA hXnorm
    _ ≤ 2 * Real.sqrt (ν ^ 2 +
        8 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      rw [hreverse_eq]
      exact hreverse

/-- The unitary-pullback form of the reverse estimate.  The pulled-back algebra retains
the source block sizes and scales, so both median formulas use `summandScale A P`. -/
theorem median_unitary_reverse_near_of_common_median {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (t : Fin P.count → Fin P.count → ℝ)
    (a : Fin P.count → ℝ) (ν : ℝ)
    (ht : ∀ i j, 0 < t i j)
    (ha : ∀ i j, 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j →
      a i = summandScale A P i / (summandScale A P i + t i j))
    (hb : ∀ i j, 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j →
      a j = summandScale A P j / (summandScale A P j + t i j))
    (hnear : MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν)
    (hcenter : ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j * (|a i - 1 / 2| + |a j - 1 / 2|) ≤
        2 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d))) :
    MatrixNearInclusion A (matrixUnitaryPullbackAlgebra A U)
      (2 * Real.sqrt (ν ^ 2 +
        8 * hsNorm (matrixStarBlockScalar A P a - (1 / 2 : ℂ) • (1 : CMatrix d)))) := by
  apply median_reverse_near_of_common_median A (matrixUnitaryPullbackAlgebra A U) P
    (matrixUnitaryPullbackBlocks A U P) t a a ν ht ha _ hnear hcenter
  intro i j hij
  rw [hb i j hij]
  unfold summandScale
  rw [matrixUnitaryPullbackBlocks_multiplicity]

/-- Reverse near inclusion stated directly for the bounded transform `F`. -/
theorem median_unitary_reverse_near {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (F : CMatrix d) (t : Fin P.count → Fin P.count → ℝ)
    (a : Fin P.count → ℝ) (ν : ℝ)
    (hF : F = matrixStarBlockScalar A P a) (ht : ∀ i j, 0 < t i j)
    (ha : ∀ i j, 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j →
      a i = summandScale A P i / (summandScale A P i + t i j))
    (hb : ∀ i j, 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j →
      a j = summandScale A P j / (summandScale A P j + t i j))
    (hnear : MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν)
    (hcenter : ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j * (|a i - 1 / 2| + |a j - 1 / 2|) ≤
        2 * hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d))) :
    MatrixNearInclusion A (matrixUnitaryPullbackAlgebra A U)
      (2 * Real.sqrt (ν ^ 2 + 8 * hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d)))) := by
  subst F
  exact median_unitary_reverse_near_of_common_median A P U t a ν ht ha hb hnear hcenter

end PolyCounterexample.Blueprint
