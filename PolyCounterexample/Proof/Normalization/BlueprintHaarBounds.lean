module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarProjections

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

private theorem compressedUnit_sq {d : ℕ} (p : CMatrix d) (hp : IsStarProjection p)
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B)
    (j : Fin Q.count) (k l : Fin (Q.size j)) :
    hsNorm (p * B.subtype (matrixStarBlockUnit B Q j k l)) ^ 2 =
      (normalizedTrace (p * B.subtype (matrixStarBlockUnit B Q j k k))).re := by
  let e := B.subtype (matrixStarBlockUnit B Q j k l)
  have he : e * star e = B.subtype (matrixStarBlockUnit B Q j k k) := by
    simp only [e, ← map_star, ← map_mul, matrixStarBlockUnit_star, matrixStarBlockUnit_mul,
      ite_true]
  have ht := congrArg Complex.re (normalizedTrace_gram (p * e))
  simp only [star_mul, hp.isSelfAdjoint.star_eq, Complex.ofReal_re] at ht
  rw [mul_assoc (star e), ← mul_assoc p p, hp.isIdempotentElem.eq,
    normalizedTrace_mul_comm (star e), mul_assoc p, he] at ht
  exact ht.symm

theorem haarOverlapCoefficient_le_right {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    haarOverlapCoefficient A B P Q i j ≤
      (normalizedTrace (summandProjection A P i * summandProjection B Q j)).re *
        summandScale B Q j := by
  let p := summandProjection A P i
  have hp : IsStarProjection p := by
    simpa only [p, summandProjection_eq_matrixStarBlockSupport] using
      matrixStarBlockSupport_projection A P i
  have hmem : p ∈ A := by
    simpa only [p, summandProjection_eq_matrixStarBlockSupport] using matrixStarBlockSupport_mem A P i
  have hle (k l : Fin (Q.size j)) :
      hsNorm (p * matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q j k l)))^2 ≤
      (normalizedTrace (p * B.subtype (matrixStarBlockUnit B Q j k k))).re := by
    rw [← compressedUnit_sq p hp B Q j k l, ← matrixTraceProjection_mul_left A p _ hmem]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) (matrixTraceProjection_hsNorm_le _ _) 2
  rw [haarOverlapCoefficient_eq_energy]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hle k l)))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Complex.re_sum, ← normalizedTrace_sum]
  unfold summandScale
  change _ = (normalizedTrace (p * ∑ k, B.subtype (matrixStarBlockUnit B Q j k k))).re * _
  ring

/-- The overlap coefficient is nonnegative and bounded by both summand scales. -/
theorem haarOverlapCoefficient_bounds {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    0 ≤ haarOverlapCoefficient A B P Q i j ∧ haarOverlapCoefficient A B P Q i j ≤
      (normalizedTrace (summandProjection A P i * summandProjection B Q j)).re *
        min (summandScale A P i) (summandScale B Q j) := by
  constructor
  · unfold haarOverlapCoefficient
    positivity
  · have h := haarOverlapCoefficient_le_right A B P Q i j
    have h' := haarOverlapCoefficient_le_right B A Q P j i
    rw [← haarOverlapCoefficient_comm A B P Q i j, normalizedTrace_mul_comm] at h'
    rcases le_total (summandScale A P i) (summandScale B Q j) with hl | hr
    · rwa [min_eq_left hl]
    · rwa [min_eq_right hr]

theorem hsNorm_sq_eq_sum_compressions {d : ℕ} (A : StarSubalgebra ℂ (CMatrix d))
    (P : MatrixSubalgebraStarBlocks A) (X : CMatrix d) :
    hsNorm X ^ 2 = ∑ i, hsNorm (summandProjection A P i * X) ^ 2 := by
  have h (i : Fin P.count) := congrArg Complex.re (normalizedTrace_gram (matrixStarBlockSupport A P i * X))
  have hterm (i : Fin P.count) : hsNorm (summandProjection A P i * X)^2 =
      (normalizedTrace (star X * matrixStarBlockSupport A P i * X)).re := by
    have hi := h i
    have hp := matrixStarBlockSupport_projection A P i
    rw [star_mul, hp.isSelfAdjoint.star_eq, mul_assoc (star X), ← mul_assoc _ _ X,
      hp.isIdempotentElem.eq, ← mul_assoc, Complex.ofReal_re] at hi
    simpa only [summandProjection_eq_matrixStarBlockSupport] using hi.symm
  simp_rw [hterm]
  rw [← Complex.re_sum, ← normalizedTrace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    matrixStarBlockSupport_sum, mul_one, normalizedTrace_gram, Complex.ofReal_re]

theorem sum_haar_weights {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) :
    ∑ i, ∑ j, (normalizedTrace (summandProjection A P i * summandProjection B Q j)).re = 1 := by
  simp only [summandProjection_eq_matrixStarBlockSupport, ← Complex.re_sum,
    ← normalizedTrace_sum, ← Matrix.mul_sum, matrixStarBlockSupport_sum, mul_one,
    normalizedTrace_one, Complex.one_re]

theorem sum_haar_normalized_coefficients {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) :
    ∑ i, ∑ j, haarOverlapCoefficient A B P Q i j / summandScale B Q j =
      ∑ j, (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l, hsNorm (matrixTraceProjection A
        (B.subtype (matrixStarBlockUnit B Q j k l)))^2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have ht : (matrixStarRepresentationMultiplicity B Q B.subtype j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (matrixStarRepresentationMultiplicity_pos B Q B.subtype Subtype.val_injective j))
  have h (i : Fin P.count) : haarOverlapCoefficient A B P Q i j / summandScale B Q j =
      (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l, hsNorm (summandProjection A P i *
        matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q j k l)))^2 := by
    rw [haarOverlapCoefficient_eq_energy, summandScale]
    field_simp
  simp_rw [h]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact (hsNorm_sq_eq_sum_compressions A P _).symm

/-- Rewrite the directed Haar defect as the sum of its normalized overlap deficits. -/
theorem haar_defect_ledger {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) :
    1 - (∑ j, (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l, hsNorm (matrixTraceProjection A
      (B.subtype (matrixStarBlockUnit B Q j k l)))^2) =
    ∑ i, ∑ j, ((normalizedTrace (summandProjection A P i * summandProjection B Q j)).re -
      haarOverlapCoefficient A B P Q i j / summandScale B Q j) := by
  simp only [Finset.sum_sub_distrib, sum_haar_weights, sum_haar_normalized_coefficients]

theorem haar_reverse_defect_ledger {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) :
    1 - (∑ i, (P.size i : ℝ)⁻¹ * ∑ k, ∑ l, hsNorm (matrixTraceProjection B
      (A.subtype (matrixStarBlockUnit A P i k l)))^2) =
    ∑ i, ∑ j, ((normalizedTrace (summandProjection A P i * summandProjection B Q j)).re -
      haarOverlapCoefficient A B P Q i j / summandScale A P i) := by
  rw [haar_defect_ledger B A Q P, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [normalizedTrace_mul_comm, haarOverlapCoefficient_comm B A Q P j i]

end PolyCounterexample.Blueprint
