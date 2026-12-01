module

public import PolyCounterexample.Proof.Normalization.BlueprintMedianOverlapWeights
import Mathlib.Tactic

/-!
# Common central atoms in median comparison

Positive block overlap forces a common nonzero central cell. On that cell the two bounded
transforms use the same central median coefficient.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Positive overlap of two simple summands gives a common nonzero `C`-cell. -/
theorem exists_common_atom_of_medianOverlapWeight_pos {d : ℕ}
    (C A B : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C)
    (P : MatrixSubalgebraStarBlocks A) (Q : MatrixSubalgebraStarBlocks B)
    (_hCA : C ≤ A) (hCB : C ≤ B) (i : Fin P.count) (j : Fin Q.count)
    (hpos : 0 < medianOverlapWeight A B P Q i j) :
    ∃ k : Fin R.count, matrixInclusionCell C A R P i k ≠ 0 ∧
      matrixInclusionCell C B R Q j k ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hpq : summandProjection A P i * summandProjection B Q j = 0 := by
    rw [summandProjection_eq_matrixStarBlockSupport, summandProjection_eq_matrixStarBlockSupport,
      ← matrixInclusionCell_row_sum C A R P i, ← matrixInclusionCell_row_sum C B R Q j,
      Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hkl : k = l
    · subst l
      by_cases hk : matrixInclusionCell C A R P i k = 0
      · simp [hk]
      · simp [h k hk]
    · have hc : matrixStarBlockSupport C R k * matrixStarBlockSupport C R l = 0 :=
        matrixStarBlockSupport_orthogonal C R hkl
      calc
        matrixInclusionCell C A R P i k * matrixInclusionCell C B R Q j l =
            matrixStarBlockSupport A P i *
              (matrixStarBlockSupport C R k * matrixStarBlockSupport B Q j) *
                matrixStarBlockSupport C R l := by
                  simp only [matrixInclusionCell, Matrix.mul_assoc]
        _ = matrixStarBlockSupport A P i *
              (matrixStarBlockSupport B Q j * matrixStarBlockSupport C R k) *
                matrixStarBlockSupport C R l := by
                  rw [(matrixStarBlockSupport_commutes B Q j _
                    (hCB (matrixStarBlockSupport_mem C R k))).eq.symm]
        _ = (matrixStarBlockSupport A P i * matrixStarBlockSupport B Q j) *
              (matrixStarBlockSupport C R k * matrixStarBlockSupport C R l) := by
                  simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hc, Matrix.mul_zero]
  have hz : medianOverlapWeight A B P Q i j = 0 := by
    unfold medianOverlapWeight
    rw [hpq]
    simp
  exact hpos.ne' hz

/-- On a positive-overlap pair, both bounded transforms have explicit coordinates with the same
positive central median coefficient `s k`. -/
theorem boundedTransform_coordinates_of_medianOverlapWeight_pos {d : ℕ}
    (C A B : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C)
    (P : MatrixSubalgebraStarBlocks A) (Q : MatrixSubalgebraStarBlocks B)
    (hCA : C ≤ A) (hCB : C ≤ B) (M : CMatrix d) (s : Fin R.count → ℝ)
    (hs : ∀ k, 0 < s k) (hMs : M = matrixStarBlockScalar C R s)
    (i : Fin P.count) (j : Fin Q.count)
    (hpos : 0 < medianOverlapWeight A B P Q i j) :
    ∃ k : Fin R.count, matrixInclusionCell C A R P i k ≠ 0 ∧
      matrixInclusionCell C B R Q j k ≠ 0 ∧
      matrixInclusionCell C A R P i k *
          matrixBoundedScale (matrixSubalgebraScale A P) M =
        ((summandScale A P i / (summandScale A P i + s k) : ℝ) : ℂ) •
          matrixInclusionCell C A R P i k ∧
      matrixInclusionCell C B R Q j k *
          matrixBoundedScale (matrixSubalgebraScale B Q) M =
        ((summandScale B Q j / (summandScale B Q j + s k) : ℝ) : ℂ) •
          matrixInclusionCell C B R Q j k := by
  obtain ⟨k, hik, hjk⟩ :=
    exists_common_atom_of_medianOverlapWeight_pos C A B R P Q hCA hCB i j hpos
  exact ⟨k, hik, hjk,
    matrixBoundedScale_subalgebraScale_common_atom A C P R hCA M s hs hMs k i,
    matrixBoundedScale_subalgebraScale_common_atom B C Q R hCB M s hs hMs k j⟩

/-- For `E = U* A U`, positive overlap makes the original and pulled-back bounded transforms share
`s k` on their common central atom. -/
theorem unitaryPullback_boundedTransform_coordinates_of_medianOverlapWeight_pos {d : ℕ}
    (A C : StarSubalgebra ℂ (CMatrix d)) (P : MatrixSubalgebraStarBlocks A)
    (R : MatrixSubalgebraStarBlocks C) (hCA : C ≤ A) (U : UnitaryMatrix d)
    (hUC : ∀ X ∈ C, U.val * X = X * U.val) (M : CMatrix d) (hM : M.PosDef)
    (hUM : U.val * M = M * U.val) (s : Fin R.count → ℝ) (hs : ∀ k, 0 < s k)
    (hMs : M = matrixStarBlockScalar C R s) (i j : Fin P.count)
    (hpos : 0 < medianOverlapWeight A (matrixUnitaryPullbackAlgebra A U) P
      (matrixUnitaryPullbackBlocks A U P) i j) :
    ∃ k : Fin R.count, matrixInclusionCell C A R P i k ≠ 0 ∧
      matrixInclusionCell C (matrixUnitaryPullbackAlgebra A U) R
        (matrixUnitaryPullbackBlocks A U P) j k ≠ 0 ∧
      matrixInclusionCell C A R P i k *
          matrixBoundedScale (matrixSubalgebraScale A P) M =
        ((summandScale A P i / (summandScale A P i + s k) : ℝ) : ℂ) •
          matrixInclusionCell C A R P i k ∧
      matrixInclusionCell C (matrixUnitaryPullbackAlgebra A U) R
          (matrixUnitaryPullbackBlocks A U P) j k *
          (U.valᴴ * matrixBoundedScale (matrixSubalgebraScale A P) M * U.val) =
        ((summandScale A P j / (summandScale A P j + s k) : ℝ) : ℂ) •
          matrixInclusionCell C (matrixUnitaryPullbackAlgebra A U) R
            (matrixUnitaryPullbackBlocks A U P) j k := by
  have hCE : C ≤ matrixUnitaryPullbackAlgebra A U :=
    matrixUnitaryPullback_contains_common A U C hCA hUC
  obtain ⟨k, hik, hjk⟩ := exists_common_atom_of_medianOverlapWeight_pos C A
    (matrixUnitaryPullbackAlgebra A U) R P (matrixUnitaryPullbackBlocks A U P) hCA hCE i j hpos
  exact ⟨k, hik, hjk,
    matrixBoundedScale_subalgebraScale_common_atom A C P R hCA M s hs hMs k i,
    matrixBoundedScale_unitaryPullback_common_atom A C P R hCA U hUC M hM hUM s hs hMs k j⟩

end PolyCounterexample.Blueprint
