module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarNear
public import PolyCounterexample.Proof.Normalization.BlueprintMedianOverlapWeights
public import PolyCounterexample.Proof.Normalization.BlueprintMedianSums
public import ThomGame.Analysis.MatrixRectangleParseval
import Mathlib.Tactic

/-!
# Forward matrix estimate for the conditional median

This module turns the scalar coordinates on positively overlapping block pairs into the
`√2 * ν` Hilbert--Schmidt bound for the two bounded median transforms.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Zero normalized-trace overlap of two projections makes their rectangular corner zero. -/
theorem mul_eq_zero_of_normalizedTrace_mul_re_eq_zero {d : ℕ} [NeZero d]
    {p q : CMatrix d} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : (normalizedTrace (p * q)).re = 0) : p * q = 0 := by
  have hs : hsNorm (p * q) ^ 2 = 0 := by
    have he := congrArg Complex.re (normalizedTrace_gram (p * q))
    rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at he
    have hcycle : normalizedTrace (q * p * (p * q)) = normalizedTrace (p * q) := by
      calc
        normalizedTrace (q * p * (p * q)) = normalizedTrace (q * (p * p) * q) := by
          simp only [Matrix.mul_assoc]
        _ = normalizedTrace (q * p * q) := by rw [hp.isIdempotentElem.eq]
        _ = normalizedTrace (q * (p * q)) := by rw [Matrix.mul_assoc]
        _ = normalizedTrace ((p * q) * q) := normalizedTrace_mul_comm _ _
        _ = normalizedTrace (p * q) := by rw [Matrix.mul_assoc, hq.isIdempotentElem.eq]
    rw [hcycle] at he
    simpa only [Complex.ofReal_re, h] using he.symm
  exact (hsNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp hs)

/-- Zero overlap of two simple-summand projections makes their rectangular corner zero. -/
theorem summandProjection_mul_eq_zero_of_medianOverlapWeight_eq_zero {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count)
    (h : medianOverlapWeight A B P Q i j = 0) :
    summandProjection A P i * summandProjection B Q j = 0 := by
  apply mul_eq_zero_of_normalizedTrace_mul_re_eq_zero
  · rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection A P i
  · rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection B Q j
  · exact h

/-- Scalar localization on positively overlapping rectangles gives the exact squared norm. -/
theorem hsNorm_sub_sq_of_medianOverlapWeight_localization {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (F G : CMatrix d) (δ : Fin P.count → Fin Q.count → ℝ)
    (hFcomm : ∀ i, Commute F (summandProjection A P i))
    (hGcomm : ∀ j, Commute G (summandProjection B Q j))
    (hlocal : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      summandProjection A P i * (G - F) * summandProjection B Q j =
        (δ i j : ℂ) • (summandProjection A P i * summandProjection B Q j)) :
    hsNorm (G - F) ^ 2 = ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (δ i j) ^ 2 := by
  let p := fun i ↦ summandProjection A P i
  let q := fun j ↦ summandProjection B Q j
  let X := fun i j ↦ p i * (G - F) * q j
  have hp (i : Fin P.count) : IsStarProjection (p i) := by
    change IsStarProjection (summandProjection A P i)
    rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection A P i
  have hq (j : Fin Q.count) : IsStarProjection (q j) := by
    change IsStarProjection (summandProjection B Q j)
    rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection B Q j
  have hporth : Pairwise (fun i k ↦ p i * p k = 0) := by
    intro i k hik
    change summandProjection A P i * summandProjection A P k = 0
    simp_rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_orthogonal A P hik
  have hqorth : Pairwise (fun j k ↦ q j * q k = 0) := by
    intro j k hjk
    change summandProjection B Q j * summandProjection B Q k = 0
    simp_rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_orthogonal B Q hjk
  have hsum : (∑ i, ∑ j, X i j) = G - F := by
    simp only [X, ← Finset.mul_sum]
    rw [show (∑ j, q j) = 1 by
      change (∑ j, summandProjection B Q j) = 1
      simp_rw [summandProjection_eq_matrixStarBlockSupport]
      rw [matrixStarBlockSupport_sum]]
    simp only [Matrix.mul_one, ← Finset.sum_mul]
    rw [show (∑ i, p i) = 1 by
      change (∑ i, summandProjection A P i) = 1
      simp_rw [summandProjection_eq_matrixStarBlockSupport]
      rw [matrixStarBlockSupport_sum]]
    rw [Matrix.one_mul]
  rw [← hsum, matrixRectangles_sum_hsNorm_sq p q X hp hq hporth hqorth]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : 0 < medianOverlapWeight A B P Q i j
    · rw [show X i j = (δ i j : ℂ) • (p i * q j) from hlocal i j hij]
      have hs : hsNorm (p i * q j) ^ 2 = medianOverlapWeight A B P Q i j := by
        have he := congrArg Complex.re (normalizedTrace_gram (p i * q j))
        rw [star_mul, (hp i).isSelfAdjoint.star_eq, (hq j).isSelfAdjoint.star_eq] at he
        have hcycle : normalizedTrace (q j * p i * (p i * q j)) =
            normalizedTrace (p i * q j) := by
          calc
            normalizedTrace (q j * p i * (p i * q j)) =
                normalizedTrace (q j * (p i * p i) * q j) := by
              simp only [Matrix.mul_assoc]
            _ = normalizedTrace (q j * p i * q j) := by rw [(hp i).isIdempotentElem.eq]
            _ = normalizedTrace (q j * (p i * q j)) := by rw [Matrix.mul_assoc]
            _ = normalizedTrace ((p i * q j) * q j) := normalizedTrace_mul_comm _ _
            _ = normalizedTrace (p i * q j) := by
              rw [Matrix.mul_assoc, (hq j).isIdempotentElem.eq]
        rw [hcycle] at he
        simpa only [Complex.ofReal_re, medianOverlapWeight, p, q] using he.symm
      rw [hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hs]
      ring
    · have hw : medianOverlapWeight A B P Q i j = 0 :=
        le_antisymm (le_of_not_gt hij) (medianOverlapWeight_nonneg A B P Q i j)
      have hpq : p i * q j = 0 :=
        summandProjection_mul_eq_zero_of_medianOverlapWeight_eq_zero A B P Q i j hw
      have hFzero : p i * F * q j = 0 := by
        change summandProjection A P i * F * summandProjection B Q j = 0
        rw [← (hFcomm i).eq, Matrix.mul_assoc]
        change F * (p i * q j) = 0
        rw [hpq, Matrix.mul_zero]
      have hGzero : p i * G * q j = 0 := by
        change summandProjection A P i * G * summandProjection B Q j = 0
        rw [Matrix.mul_assoc, (hGcomm j).eq, ← Matrix.mul_assoc]
        change (p i * q j) * G = 0
        rw [hpq, Matrix.zero_mul]
      change hsNorm (p i * (G - F) * q j) ^ 2 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, hGzero, hFzero, sub_zero, hsNorm_zero,
        zero_pow (by norm_num : 2 ≠ 0), hw, zero_mul]
  · intro i j
    simp only [X, ← Matrix.mul_assoc, (hp i).isIdempotentElem.eq]
  · intro i j
    simp only [X, Matrix.mul_assoc, (hq j).isIdempotentElem.eq]

/-- The shared-median localization, signed first moment and forward defect give the square bound. -/
theorem hsNorm_sub_sq_le_two_sq_of_medianOverlapWeight_localization {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (F G : CMatrix d)
    (c t : Fin P.count → Fin Q.count → ℝ) (x : Fin P.count → ℝ) (y : Fin Q.count → ℝ) (ν : ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : ∀ i j, 0 < t i j)
    (hcx : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * x i)
    (hcy : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * y j)
    (hmean : ∑ i, ∑ j, medianOverlapWeight A B P Q i j *
      (y j / (y j + t i j) - x i / (x i + t i j)) = 0)
    (hforward : ∑ i, ∑ j, (medianOverlapWeight A B P Q i j - c i j / y j) ≤ ν ^ 2)
    (hFcomm : ∀ i, Commute F (summandProjection A P i))
    (hGcomm : ∀ j, Commute G (summandProjection B Q j))
    (hlocal : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      summandProjection A P i * (G - F) * summandProjection B Q j =
        ((y j / (y j + t i j) - x i / (x i + t i j) : ℝ) : ℂ) •
          (summandProjection A P i * summandProjection B Q j)) :
    hsNorm (G - F) ^ 2 ≤ 2 * ν ^ 2 := by
  rw [hsNorm_sub_sq_of_medianOverlapWeight_localization A B P Q F G _ hFcomm hGcomm hlocal]
  simpa only [Fintype.sum_prod_type] using
    (median_forward_sum (ι := Fin P.count × Fin Q.count)
      (fun z ↦ medianOverlapWeight A B P Q z.1 z.2) (fun z ↦ c z.1 z.2)
      (fun z ↦ x z.1) (fun z ↦ y z.2) (fun z ↦ t z.1 z.2) ν
      (fun z ↦ hx z.1) (fun z ↦ hy z.2) (fun z ↦ ht z.1 z.2)
      (fun z ↦ medianOverlapWeight_nonneg A B P Q z.1 z.2)
      (fun z ↦ hcx z.1 z.2) (fun z ↦ hcy z.1 z.2)
      (by simpa only [Fintype.sum_prod_type] using hmean)
      (by simpa only [Fintype.sum_prod_type] using hforward))

/-- The forward median comparison as a Hilbert--Schmidt norm bound. -/
theorem hsNorm_sub_le_sqrt_two_mul_of_medianOverlapWeight_localization {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (F G : CMatrix d)
    (c t : Fin P.count → Fin Q.count → ℝ) (x : Fin P.count → ℝ) (y : Fin Q.count → ℝ)
    (ν : ℝ) (hν : 0 ≤ ν)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : ∀ i j, 0 < t i j)
    (hcx : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * x i)
    (hcy : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * y j)
    (hmean : ∑ i, ∑ j, medianOverlapWeight A B P Q i j *
      (y j / (y j + t i j) - x i / (x i + t i j)) = 0)
    (hforward : ∑ i, ∑ j, (medianOverlapWeight A B P Q i j - c i j / y j) ≤ ν ^ 2)
    (hFcomm : ∀ i, Commute F (summandProjection A P i))
    (hGcomm : ∀ j, Commute G (summandProjection B Q j))
    (hlocal : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      summandProjection A P i * (G - F) * summandProjection B Q j =
        ((y j / (y j + t i j) - x i / (x i + t i j) : ℝ) : ℂ) •
          (summandProjection A P i * summandProjection B Q j)) :
    hsNorm (G - F) ≤ Real.sqrt 2 * ν := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hν)).mp
  calc
    hsNorm (G - F) ^ 2 ≤ 2 * ν ^ 2 :=
      hsNorm_sub_sq_le_two_sq_of_medianOverlapWeight_localization A B P Q F G c t x y ν
        hx hy ht hcx hcy hmean hforward hFcomm hGcomm hlocal
    _ = (Real.sqrt 2 * ν) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Replace the abstract forward defect by the directed Haar defect of the near inclusion. -/
theorem hsNorm_sub_le_sqrt_two_mul_of_haarDefect {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (F G : CMatrix d)
    (μ : @Measure (unitary B) (borel _)) [@IsProbabilityMeasure _ (borel _) μ]
    (c t : Fin P.count → Fin Q.count → ℝ) (x : Fin P.count → ℝ) (y : Fin Q.count → ℝ)
    (ν : ℝ) (hν : 0 ≤ ν) (hnear : MatrixNearInclusion B A ν)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (ht : ∀ i j, 0 < t i j)
    (hcx : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * x i)
    (hcy : ∀ i j, c i j ≤ medianOverlapWeight A B P Q i j * y j)
    (hdefect : haarDefect B A μ =
      ∑ i, ∑ j, (medianOverlapWeight A B P Q i j - c i j / y j))
    (hmean : ∑ i, ∑ j, medianOverlapWeight A B P Q i j *
      (y j / (y j + t i j) - x i / (x i + t i j)) = 0)
    (hFcomm : ∀ i, Commute F (summandProjection A P i))
    (hGcomm : ∀ j, Commute G (summandProjection B Q j))
    (hlocal : ∀ i j, 0 < medianOverlapWeight A B P Q i j →
      summandProjection A P i * (G - F) * summandProjection B Q j =
        ((y j / (y j + t i j) - x i / (x i + t i j) : ℝ) : ℂ) •
          (summandProjection A P i * summandProjection B Q j)) :
    hsNorm (G - F) ≤ Real.sqrt 2 * ν := by
  apply hsNorm_sub_le_sqrt_two_mul_of_medianOverlapWeight_localization A B P Q F G c t x y ν hν
    hx hy ht hcx hcy hmean _ hFcomm hGcomm hlocal
  rw [← hdefect]
  exact haarDefect_le_sq_of_near B A μ hnear

/-- The directed Haar estimate for the bounded median transform under a unitary pullback. -/
theorem hsNorm_unitary_conj_boundedScale_le_sqrt_two_mul_of_haarDefect {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (M : CMatrix d)
    (μ : @Measure (unitary (matrixUnitaryPullbackAlgebra A U)) (borel _))
    [@IsProbabilityMeasure _ (borel _) μ]
    (c t : Fin P.count → Fin P.count → ℝ) (ν : ℝ) (hν : 0 ≤ ν)
    (hnear : MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν)
    (ht : ∀ i j, 0 < t i j)
    (hc : ∀ i j, c i j ≤ medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j *
        min (summandScale A P i) (summandScale (matrixUnitaryPullbackAlgebra A U)
          (matrixUnitaryPullbackBlocks A U P) j))
    (hdefect : haarDefect (matrixUnitaryPullbackAlgebra A U) A μ =
      ∑ i, ∑ j, (medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
        (matrixUnitaryPullbackBlocks A U P) i j - c i j /
          summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j))
    (hmean : ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j *
        (summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j /
            (summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j +
              t i j) - summandScale A P i / (summandScale A P i + t i j)) = 0)
    (hFcomm : ∀ i, Commute (matrixBoundedScale (matrixSubalgebraScale A P) M)
      (summandProjection A P i))
    (hGcomm : ∀ j, Commute
      (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val)
      (summandProjection (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j))
    (hlocal : ∀ i j, 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
        (matrixUnitaryPullbackBlocks A U P) i j →
      summandProjection A P i *
          (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val -
            matrixBoundedScale (matrixSubalgebraScale A P) M) *
        summandProjection (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j =
        ((summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j /
            (summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P) j +
              t i j) - summandScale A P i / (summandScale A P i + t i j) : ℝ) : ℂ) •
          (summandProjection A P i * summandProjection (matrixUnitaryPullbackAlgebra A U)
            (matrixUnitaryPullbackBlocks A U P) j)) :
    hsNorm (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val -
      matrixBoundedScale (matrixSubalgebraScale A P) M) ≤ Real.sqrt 2 * ν := by
  apply hsNorm_sub_le_sqrt_two_mul_of_haarDefect A (matrixUnitaryPullbackAlgebra A U) P
    (matrixUnitaryPullbackBlocks A U P) _ _ μ c t (summandScale A P)
    (summandScale (matrixUnitaryPullbackAlgebra A U) (matrixUnitaryPullbackBlocks A U P)) ν hν hnear
    (matrixSubalgebraScale_coefficient_pos A P)
    (matrixSubalgebraScale_coefficient_pos _ _) ht _ _ hdefect hmean hFcomm hGcomm hlocal
  · intro i j
    exact (hc i j).trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (medianOverlapWeight_nonneg _ _ _ _ _ _))
  · intro i j
    exact (hc i j).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
      (medianOverlapWeight_nonneg _ _ _ _ _ _))

end PolyCounterexample.Blueprint
