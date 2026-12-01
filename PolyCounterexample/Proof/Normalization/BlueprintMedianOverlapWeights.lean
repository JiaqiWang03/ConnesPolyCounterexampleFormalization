module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarProjections
public import ThomGame.Analysis.MatrixBoundedScaleCells
public import ThomGame.Analysis.MatrixProjectionExclusion
public import ThomGame.Analysis.MatrixUnitaryPullbackBlocks
import Mathlib.Tactic

/-!
# Matrix block weights for median comparison

This module proves the exact Hilbert--Schmidt expansion used in Corollary 4.7 and the
value of the bounded median transform on a common central atom.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The normalized-trace overlap of two simple-summand projections. -/
def medianOverlapWeight {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) : ℝ :=
  (normalizedTrace (summandProjection A P i * summandProjection B Q j)).re

/-- Overlap weights are nonnegative because they are traces of products of projections. -/
theorem medianOverlapWeight_nonneg {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    0 ≤ medianOverlapWeight A B P Q i j := by
  have hp : IsStarProjection (summandProjection A P i) := by
    rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection A P i
  have hq : IsStarProjection (summandProjection B Q j) := by
    rw [summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockSupport_projection B Q j
  exact (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hp.nonneg hq.nonneg)).1

theorem medianOverlapWeight_comm {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) (j : Fin Q.count) :
    medianOverlapWeight A B P Q i j = medianOverlapWeight B A Q P j i := by
  unfold medianOverlapWeight
  rw [normalizedTrace_mul_comm]

@[simp] theorem medianOverlapWeight_row_sum {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (i : Fin P.count) :
    ∑ j, medianOverlapWeight A B P Q i j = (normalizedTrace (summandProjection A P i)).re := by
  simp only [medianOverlapWeight, ← Complex.re_sum, ← normalizedTrace_sum, ← Finset.mul_sum]
  simp_rw [summandProjection_eq_matrixStarBlockSupport]
  rw [matrixStarBlockSupport_sum, Matrix.mul_one]

@[simp] theorem medianOverlapWeight_column_sum {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count) :
    ∑ i, medianOverlapWeight A B P Q i j = (normalizedTrace (summandProjection B Q j)).re := by
  simp only [medianOverlapWeight, ← Complex.re_sum, ← normalizedTrace_sum, ← Finset.sum_mul]
  simp_rw [summandProjection_eq_matrixStarBlockSupport]
  rw [matrixStarBlockSupport_sum, Matrix.one_mul]

private theorem matrixStarBlockScalar_isSelfAdjoint {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (a : Fin P.count → ℝ) : IsSelfAdjoint (matrixStarBlockScalar A P a) := by
  show star (matrixStarBlockScalar A P a) = matrixStarBlockScalar A P a
  simp only [matrixStarBlockScalar, matrixPartitionScalarSum, star_sum, star_smul,
    Complex.star_def, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [(matrixStarBlockSupport_projection A P i).isSelfAdjoint.star_eq]

private theorem normalizedTrace_matrixStarBlockScalar_mul_re {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) (b : Fin Q.count → ℝ) :
    (normalizedTrace (matrixStarBlockScalar A P a * matrixStarBlockScalar B Q b)).re =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (a i * b j) := by
  simp only [matrixStarBlockScalar, matrixPartitionScalarSum, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, normalizedTrace_sum, normalizedTrace_smul,
    Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [medianOverlapWeight, summandProjection_eq_matrixStarBlockSupport]
  ring

private theorem normalizedTrace_matrixStarBlockScalar_re {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) :
    (normalizedTrace (matrixStarBlockScalar A P a)).re =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * a i := by
  simp only [matrixStarBlockScalar, matrixPartitionScalarSum, normalizedTrace_sum,
    normalizedTrace_smul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  have hi := medianOverlapWeight_row_sum A B P Q i
  simp only [summandProjection_eq_matrixStarBlockSupport] at hi
  rw [← hi, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Expanding two real block scalars in their overlap weights gives their exact squared distance. -/
theorem hsNorm_matrixStarBlockScalar_sub_sq {d : ℕ}
    (A B : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (Q : MatrixSubalgebraStarBlocks B) (a : Fin P.count → ℝ) (b : Fin Q.count → ℝ) :
    hsNorm (matrixStarBlockScalar B Q b - matrixStarBlockScalar A P a) ^ 2 =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (b j - a i) ^ 2 := by
  have ha : IsSelfAdjoint (matrixStarBlockScalar A P a) :=
    matrixStarBlockScalar_isSelfAdjoint A P a
  have hb : IsSelfAdjoint (matrixStarBlockScalar B Q b) :=
    matrixStarBlockScalar_isSelfAdjoint B Q b
  rw [hsNorm_sub_sq_selfAdjoint hb ha, matrixStarBlockScalar_mul, matrixStarBlockScalar_mul]
  have haa : (normalizedTrace (matrixStarBlockScalar A P (a * a))).re =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (a i) ^ 2 := by
    rw [normalizedTrace_matrixStarBlockScalar_re A B P Q]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.mul_apply]
    ring
  have hbb : (normalizedTrace (matrixStarBlockScalar B Q (b * b))).re =
      ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (b j) ^ 2 := by
    rw [normalizedTrace_matrixStarBlockScalar_re B A Q P]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← medianOverlapWeight_comm]
    simp only [Pi.mul_apply]
    ring
  rw [normalizedTrace_mul_comm (matrixStarBlockScalar B Q b) (matrixStarBlockScalar A P a),
    haa, hbb, normalizedTrace_matrixStarBlockScalar_mul_re A B P Q]
  have hcross :
      (∑ i, ∑ j, medianOverlapWeight A B P Q i j * (a i * b j)) =
        ∑ i, ∑ j, medianOverlapWeight A B P Q i j * b j * a i := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htwo :
      2 * (∑ i, ∑ j, medianOverlapWeight A B P Q i j * b j * a i) =
        ∑ i, ∑ j, medianOverlapWeight A B P Q i j * (2 * b j * a i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [sub_sq, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcross, htwo]

/-- Pulling back block scalars by a unitary preserves their real coordinates. -/
theorem matrixStarBlockScalar_unitaryPullback {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (a : Fin P.count → ℝ) :
    matrixStarBlockScalar (matrixUnitaryPullbackAlgebra A U)
        (matrixUnitaryPullbackBlocks A U P) a =
      U.valᴴ * matrixStarBlockScalar A P a * U.val := by
  have h := matrixStarBlocksTransport_scalar A (matrixUnitaryPullbackAlgebra A U) P
    (matrixUnitaryPullbackEquiv A U) a
  have hv := congrArg Subtype.val h
  change U.val * matrixStarBlockScalar (matrixUnitaryPullbackAlgebra A U)
    (matrixUnitaryPullbackBlocks A U P) a * U.valᴴ = matrixStarBlockScalar A P a at hv
  rw [← hv]
  have hi := (matrixUnitaryConjugation_inv U
    (matrixStarBlockScalar (matrixUnitaryPullbackAlgebra A U)
      (matrixUnitaryPullbackBlocks A U P) a)).symm
  simpa only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using hi

/-- The Corollary 4.7 squared-norm formula for the conjugate of a real block scalar. -/
theorem hsNorm_unitary_conj_matrixStarBlockScalar_sub_sq {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (U : UnitaryMatrix d) (a : Fin P.count → ℝ) :
    hsNorm (U.valᴴ * matrixStarBlockScalar A P a * U.val - matrixStarBlockScalar A P a) ^ 2 =
      ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
        (matrixUnitaryPullbackBlocks A U P) i j * (a j - a i) ^ 2 := by
  rw [← matrixStarBlockScalar_unitaryPullback]
  exact hsNorm_matrixStarBlockScalar_sub_sq A (matrixUnitaryPullbackAlgebra A U) P
    (matrixUnitaryPullbackBlocks A U P) a a

/-- The same formula for `F_A`, once its real block coordinates have been supplied. -/
theorem hsNorm_unitary_conj_boundedScale_sub_sq {d : ℕ}
    (A : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (M : CMatrix d) (U : UnitaryMatrix d) (a : Fin P.count → ℝ)
    (hF : matrixBoundedScale (matrixSubalgebraScale A P) M = matrixStarBlockScalar A P a) :
    hsNorm (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val -
      matrixBoundedScale (matrixSubalgebraScale A P) M) ^ 2 =
        ∑ i, ∑ j, medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
          (matrixUnitaryPullbackBlocks A U P) i j * (a j - a i) ^ 2 := by
  rw [hF]
  exact hsNorm_unitary_conj_matrixStarBlockScalar_sub_sq A P U a

/-- On the joint cell of `A`-block `i` and central atom `k`, the bounded transform is
`a i / (a i + s k)`. -/
theorem matrixBoundedScale_common_atom {d : ℕ}
    (C A : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C)
    (P : MatrixSubalgebraStarBlocks A) (hCA : C ≤ A)
    (a : Fin P.count → ℝ) (s : Fin R.count → ℝ)
    (ha : ∀ i, 0 < a i) (hs : ∀ k, 0 < s k) (k : Fin R.count) (i : Fin P.count) :
    matrixInclusionCell C A R P i k *
        matrixBoundedScale (matrixStarBlockScalar A P a) (matrixStarBlockScalar C R s) =
      ((a i / (a i + s k) : ℝ) : ℂ) • matrixInclusionCell C A R P i k := by
  rw [matrixBoundedScale_inclusionFormula C A R P hCA a s ha hs]
  simpa only [matrixInclusionCellScalar, boundedScaleScalar] using
    (matrixPartitionScalarSum_block_left
      (fun u : Fin P.count × Fin R.count ↦ matrixInclusionCell C A R P u.1 u.2)
      (fun u ↦ matrixInclusionCell_projection C A R P hCA u.1 u.2)
      (matrixInclusionCell_orthogonal C A R P hCA)
      (fun u ↦ ((boundedScaleScalar (a u.1) (s u.2) : ℝ) : ℂ)) (i, k))

/-- The actual subalgebra scale has value `summandScale A P i / (summandScale A P i + s k)`
on the joint cell with central atom `k`. -/
theorem matrixBoundedScale_subalgebraScale_common_atom {d : ℕ}
    (A C : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (R : MatrixSubalgebraStarBlocks C) (hCA : C ≤ A) (M : CMatrix d)
    (s : Fin R.count → ℝ) (hs : ∀ k, 0 < s k)
    (hMs : M = matrixStarBlockScalar C R s) (k : Fin R.count) (i : Fin P.count) :
    matrixInclusionCell C A R P i k * matrixBoundedScale (matrixSubalgebraScale A P) M =
      ((summandScale A P i / (summandScale A P i + s k) : ℝ) : ℂ) •
        matrixInclusionCell C A R P i k := by
  rw [hMs]
  exact matrixBoundedScale_common_atom C A R P hCA
    (fun i ↦ (P.size i : ℝ) / matrixStarRepresentationMultiplicity A P A.subtype i) s
    (matrixSubalgebraScale_coefficient_pos A P) hs k i

/-- The pulled-back transform uses the same central-atom parameter and the transported scale. -/
theorem matrixBoundedScale_unitaryPullback_common_atom {d : ℕ}
    (A C : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (R : MatrixSubalgebraStarBlocks C) (hCA : C ≤ A) (U : UnitaryMatrix d)
    (hUC : ∀ X ∈ C, U.val * X = X * U.val) (M : CMatrix d) (hM : M.PosDef)
    (hUM : U.val * M = M * U.val) (s : Fin R.count → ℝ) (hs : ∀ k, 0 < s k)
    (hMs : M = matrixStarBlockScalar C R s) (k : Fin R.count) (j : Fin P.count) :
    matrixInclusionCell C (matrixUnitaryPullbackAlgebra A U) R
        (matrixUnitaryPullbackBlocks A U P) j k *
        (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val) =
      ((summandScale A P j / (summandScale A P j + s k) : ℝ) : ℂ) •
        matrixInclusionCell C (matrixUnitaryPullbackAlgebra A U) R
          (matrixUnitaryPullbackBlocks A U P) j k := by
  have hCE : C ≤ matrixUnitaryPullbackAlgebra A U :=
    matrixUnitaryPullback_contains_common A U C hCA hUC
  rw [← matrixUnitaryPullbackBlocks_boundedScale A U P M hM hUM, hMs]
  simpa only [matrixSubalgebraScale, summandScale, matrixUnitaryPullbackBlocks_multiplicity] using
    (matrixBoundedScale_common_atom C (matrixUnitaryPullbackAlgebra A U) R
      (matrixUnitaryPullbackBlocks A U P) hCE
      (fun j ↦ ((matrixUnitaryPullbackBlocks A U P).size j : ℝ) /
        matrixStarRepresentationMultiplicity (matrixUnitaryPullbackAlgebra A U)
          (matrixUnitaryPullbackBlocks A U P) (matrixUnitaryPullbackAlgebra A U).subtype j)
      s (matrixSubalgebraScale_coefficient_pos _ _) hs k j)

end PolyCounterexample.Blueprint
