module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarMoments
public import ThomGame.Analysis.MatrixBlockExpectationEntries
public import ThomGame.Analysis.MatrixStarBlockScalarCoordinates

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

@[simp] theorem summandProjection_eq_matrixStarBlockSupport {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A) (i : Fin P.count) :
    summandProjection A P i = matrixStarBlockSupport A P i := by
  exact (matrixStarBlockSupport_diagonal_sum A P i).symm

/-- Compression by a simple-summand projection preserves its own coordinates and kills the rest. -/
theorem matrixBlockExpectation_compression_equiv {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A) (i : Fin P.count)
    (X : CMatrix d) (k : Fin P.count) :
    P.equiv (matrixBlockExpectation A (X * summandProjection A P i)) k =
      if k = i then P.equiv (matrixBlockExpectation A X) k else 0 := by
  simp only [summandProjection_eq_matrixStarBlockSupport, matrixBlockExpectation,
    matrixTraceProjection_mul_right A X _ (matrixStarBlockSupport_mem A P i)]
  change P.equiv (matrixBlockExpectation A X * matrixAlgebraicBlockSupport A P.toAlgebraic i) k = _
  have hs : P.equiv (matrixAlgebraicBlockSupport A P.toAlgebraic i) k =
      if i = k then (1 : CMatrix (P.size k)) else 0 :=
    matrixAlgebraicBlockSupport_equiv A P.toAlgebraic i k
  rw [map_mul, Pi.mul_apply, hs]
  by_cases h : k = i
  · subst k
    simp [matrixBlockExpectation]
  · simp [h, Ne.symm h]

/-- The squared HS energy of a compressed conditional expectation in matrix-unit coordinates. -/
theorem matrixBlockCompression_energy {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A) (i : Fin P.count)
    (X : CMatrix d) :
    hsNorm (summandProjection A P i * matrixTraceProjection A X) ^ 2 =
      (d : ℝ) / matrixStarRepresentationMultiplicity A P A.subtype i *
        ∑ a, ∑ b, ‖normalizedTrace (A.subtype (matrixStarBlockUnit A P i b a) * X)‖ ^ 2 := by
  have hp : summandProjection A P i * matrixTraceProjection A X =
      matrixTraceProjection A (X * summandProjection A P i) := by
    rw [matrixTraceProjection_mul_right A X _ (summandProjection_eq_matrixStarBlockSupport A P i ▸
      matrixStarBlockSupport_mem A P i)]
    rw [summandProjection_eq_matrixStarBlockSupport]
    exact (matrixStarBlockSupport_commutes A P i _ (matrixTraceProjection_mem A X)).eq
  rw [hp, ← rectHSNorm_eq_hsNorm, matrixBlockExpectation_hsNorm_sq A P d]
  rw [Finset.sum_eq_single i]
  · rw [matrixBlockExpectation_compression_equiv]
    simp only [ite_true, rectHSNorm_sq]
    simp_rw [matrixBlockExpectation_entry]
    have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hs : (matrixStarRepresentationMultiplicity A P A.subtype i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt
        (matrixStarRepresentationMultiplicity_pos A P A.subtype Subtype.val_injective i))
    simp only [normalizedTrace, norm_div, Complex.norm_natCast, div_pow]
    field_simp
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    field_simp
  · intro k _ hki
    rw [matrixBlockExpectation_compression_equiv, ite_eq_right_iff.mpr (by simp [hki])]
    simp
  · simp

/-- The symmetric coefficient attached to a pair of simple summands. -/
def haarOverlapCoefficient {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) : ℝ :=
  (d : ℝ) / (matrixStarRepresentationMultiplicity A P A.subtype i *
    matrixStarRepresentationMultiplicity B Q B.subtype j) *
    ∑ k, ∑ l, ∑ a, ∑ b, ‖normalizedTrace
      (A.subtype (matrixStarBlockUnit A P i b a) * B.subtype (matrixStarBlockUnit B Q j k l))‖ ^ 2

/-- The coefficient is the multiplicity-normalized energy of the compressed matrix units. -/
theorem haarOverlapCoefficient_eq_energy {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    haarOverlapCoefficient A B P Q i j =
      (matrixStarRepresentationMultiplicity B Q B.subtype j : ℝ)⁻¹ *
        ∑ k, ∑ l, hsNorm (summandProjection A P i * matrixTraceProjection A
          (B.subtype (matrixStarBlockUnit B Q j k l))) ^ 2 := by
  simp_rw [matrixBlockCompression_energy]
  unfold haarOverlapCoefficient
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hs : (matrixStarRepresentationMultiplicity A P A.subtype i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (matrixStarRepresentationMultiplicity_pos A P A.subtype Subtype.val_injective i))
  have ht : (matrixStarRepresentationMultiplicity B Q B.subtype j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt
      (matrixStarRepresentationMultiplicity_pos B Q B.subtype Subtype.val_injective j))
  simp only [Finset.mul_sum]
  field_simp

/-- Haar overlap coefficients are symmetric in the two algebras and summand indices. -/
theorem haarOverlapCoefficient_comm {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    haarOverlapCoefficient A B P Q i j = haarOverlapCoefficient B A Q P j i := by
  unfold haarOverlapCoefficient
  rw [mul_comm (matrixStarRepresentationMultiplicity A P A.subtype i : ℝ)]
  congr 1
  conv_lhs =>
    enter [2, k, 2, l, 2, a, 2, b]
    rw [normalizedTrace_mul_comm]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, l, 2, k]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, l]
    rw [Finset.sum_comm]
    enter [2, b, 2, k]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, b, 2, l]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, b]
    rw [Finset.sum_comm]

end PolyCounterexample.Blueprint
