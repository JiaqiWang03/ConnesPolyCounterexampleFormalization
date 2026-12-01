module

public import PolyCounterexample.Spec.SectionFourHaar
public import PolyCounterexample.Proof.Normalization.BlueprintHaarNear
public import PolyCounterexample.Proof.Normalization.BlueprintMedianSums
public import ThomGame.Analysis.MatrixStarBlockScalarCoordinates
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

/-!
# Median comparison from Haar overlap

This module supplies the matrix-level step between the scalar median estimates and
`Blueprint.MedianComparison`.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A positive matrix central in a matrix subalgebra has nonnegative real block coefficients. -/
theorem exists_blockScalar_of_posDef_of_commutes {d : ℕ}
    (C : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C)
    (M : CMatrix d) (hMC : M ∈ C) (hcomm : ∀ Y ∈ C, Commute M Y) (hM : M.PosDef) :
    ∃ s : Fin R.count → ℝ, (∀ i, 0 < s i) ∧ M = matrixStarBlockScalar C R s := by
  classical
  let : IsClosed (C : Set (CMatrix d)) := C.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let : StarOrderedRing C := Subtype.starOrderedRing C
  let X : C := ⟨M, hMC⟩
  have hblock (i : Fin R.count) : ∃ z : ℂ, R.equiv X i = Matrix.scalar _ z := by
    have hc (a b : Fin (R.size i)) :
        Commute (Matrix.single a b (1 : ℂ)) (R.equiv X i) := by
      let Y : C := R.equiv.symm (Pi.single i (Matrix.single a b (1 : ℂ)))
      have hY : Commute X Y := by
        change X * Y = Y * X
        apply Subtype.ext
        exact (hcomm Y Y.property).eq
      have he := congrArg R.equiv hY.eq
      have hi := congrFun he i
      simpa [Commute, SemiconjBy, Y] using hi.symm
    have hrow (a b c : Fin (R.size i)) (hcb : c ≠ b) : R.equiv X i b c = 0 := by
      have he := Matrix.ext_iff.mpr (hc a b).eq a c
      simp_all
    have hcol (a b c : Fin (R.size i)) (hca : c ≠ a) : R.equiv X i c a = 0 := by
      have he := Matrix.ext_iff.mpr (hc a b).eq c b
      simp_all
    have hdiag (a b : Fin (R.size i)) : R.equiv X i a a = R.equiv X i b b := by
      have he := Matrix.ext_iff.mpr (hc a b).eq a b
      simp_all
    let a : Fin (R.size i) := ⟨0, R.size_pos i⟩
    refine ⟨R.equiv X i a a, ?_⟩
    ext b c
    simp only [Matrix.scalar_apply]
    by_cases hbc : b = c
    · subst c
      rw [Matrix.diagonal_apply_eq]
      exact hdiag b a
    · rw [Matrix.diagonal_apply_ne _ hbc]
      exact hrow a b c (Ne.symm hbc)
  choose z hz using hblock
  have hzreal (i : Fin R.count) : z i = ((z i).re : ℂ) := by
    have hX : star X = X := Subtype.ext hM.1
    have hs := congrArg (fun Y : C ↦ R.equiv Y i) hX
    rw [map_star] at hs
    let a : Fin (R.size i) := ⟨0, R.size_pos i⟩
    have he := congrArg (fun Y : CMatrix (R.size i) ↦ Y a a) hs
    have hc : (starRingEnd ℂ) (z i) = z i := by
      simpa [hz i, Matrix.star_eq_conjTranspose, Matrix.scalar_apply, Complex.star_def] using he
    exact (Complex.conj_eq_iff_re.mp hc).symm
  let s : Fin R.count → ℝ := fun i ↦ (z i).re
  have hsnonneg (i : Fin R.count) : 0 ≤ s i := by
    have hn : 0 ≤ R.equiv X := map_nonneg R.equiv.toStarAlgHom hM.posSemidef.nonneg
    have hi := hn i
    rw [hz i, Matrix.scalar_apply] at hi
    let a : Fin (R.size i) := ⟨0, R.size_pos i⟩
    have hp := Matrix.posSemidef_diagonal_iff.mp (Matrix.nonneg_iff_posSemidef.mp hi) a
    rw [hzreal i] at hp
    exact (Complex.nonneg_iff.mp hp).1
  have he : X = matrixStarBlockScalarElement C R s := by
    apply R.equiv.injective
    funext i
    change R.equiv X i = R.equiv (matrixStarBlockScalarElement C R s) i
    rw [hz i, matrixStarBlockScalarElement_equiv]
    ext a b
    simp only [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_one]
      exact hzreal i
    · simp [hab]
  have hMs : M = matrixStarBlockScalar C R s := congrArg Subtype.val he
  refine ⟨s, fun i ↦ lt_of_le_of_ne (hsnonneg i) (fun hzero ↦ ?_), hMs⟩
  have hsi : s i = 0 := hzero.symm
  have hmul : M * matrixStarBlockSupport C R i = 0 := by
    rw [hMs, (matrixStarBlockScalar_commutes C R s _
      (matrixStarBlockSupport_mem C R i)).eq, matrixStarBlockScalar_block, hsi]
    simp
  have hsupport : matrixStarBlockSupport C R i = 0 := by
    apply hM.isUnit.mul_left_cancel
    simpa using hmul
  have hr := matrixStarBlockSupport_rank C R i
  rw [hsupport, Matrix.rank_zero] at hr
  have hp := Nat.mul_pos (R.size_pos i)
    (matrixStarRepresentationMultiplicity_pos C R C.subtype Subtype.val_injective i)
  omega

/-- Real block scalars are determined by their coefficients. -/
theorem matrixStarBlockScalar_injective {d : ℕ}
    (C : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C) :
    Function.Injective (matrixStarBlockScalar C R) := by
  classical
  intro a b hab
  have he : matrixStarBlockScalarElement C R a = matrixStarBlockScalarElement C R b :=
    Subtype.ext hab
  funext i
  have hi : (a i : ℂ) • (1 : CMatrix (R.size i)) = (b i : ℂ) • 1 := by
    rw [← matrixStarBlockScalarElement_equiv, ← matrixStarBlockScalarElement_equiv]
    exact congrFun (congrArg R.equiv he) i
  let e : Fin (R.size i) := ⟨0, R.size_pos i⟩
  have hentry := congrArg (fun M : CMatrix (R.size i) ↦ M e e) hi
  exact Complex.ofReal_inj.mp (by simpa using hentry)

/-- Existence and uniqueness of the positive conditional median, with membership in `C` rather
than merely in its center. -/
theorem exists_unique_blueprint_median {d : ℕ} [NeZero d]
    (A C : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks A)
    (hCZ : C ≤ starSubalgebraCenter A) :
    ∃ M : CMatrix d,
      (M ∈ C ∧ M.PosDef ∧
        matrixTraceProjection C (matrixBoundedScale (matrixSubalgebraScale A Q) M) =
          (1 / 2 : ℂ) • (1 : CMatrix d)) ∧
      ∀ M' : CMatrix d, M' ∈ C ∧ M'.PosDef ∧
        matrixTraceProjection C (matrixBoundedScale (matrixSubalgebraScale A Q) M') =
          (1 / 2 : ℂ) • (1 : CMatrix d) → M' = M := by
  classical
  obtain ⟨R⟩ := exists_matrixSubalgebraStarBlocks C
  have hCA : C ≤ A := hCZ.trans (starSubalgebraCenter_le A)
  let a : Fin Q.count → ℝ := fun j ↦
    (Q.size j : ℝ) / matrixStarRepresentationMultiplicity A Q A.subtype j
  have ha : ∀ j, 0 < a j := matrixSubalgebraScale_coefficient_pos A Q
  refine ⟨matrixSubalgebraConditionalMedian C A R Q hCA, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact starSubalgebraCenter_le C (matrixSubalgebraConditionalMedian_center C A R Q hCA)
  · exact matrixSubalgebraConditionalMedian_posDef C A R Q hCA
  · exact matrixSubalgebraConditionalMedian_expectation C A R Q hCA
  intro M' hM'
  have hcomm : ∀ Y ∈ C, Commute M' Y := by
    intro Y hY
    exact (((mem_starSubalgebraCenter_iff A M').mp (hCZ hM'.1)).2 Y (hCA hY)).symm
  obtain ⟨s, hs, hMs⟩ := exists_blockScalar_of_posDef_of_commutes C R M' hM'.1 hcomm hM'.2.1
  have he := hM'.2.2
  rw [hMs, show matrixSubalgebraScale A Q = matrixStarBlockScalar A Q a from rfl,
    matrixBoundedScale_inclusion_expectation C A R Q hCA a s ha hs,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← matrixStarBlockScalar_const C R (1 / 2)] at he
  have hcoeff := congrFun (matrixStarBlockScalar_injective C R he)
  change M' = matrixConditionalScaleMedian C A R Q hCA a ha
  rw [hMs, matrixConditionalScaleMedian]
  congr 1
  funext i
  apply (exists_unique_weightedScaleMedian
    (fun j ↦ matrixInclusionConditionalWeight C A R Q hCA j i) a
    (fun j ↦ matrixInclusionConditionalWeight_nonneg C A R Q hCA j i)
    (matrixInclusionConditionalWeight_sum C A R Q hCA i) ha).unique
  · exact ⟨hs i, hcoeff i⟩
  · exact ⟨matrixConditionalScaleMedianCoefficients_pos C A R Q hCA a ha i,
      matrixConditionalScaleMedianCoefficients_mean C A R Q hCA a ha i⟩

end PolyCounterexample.Blueprint
