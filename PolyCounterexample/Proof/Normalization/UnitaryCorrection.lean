module

public import ThomGame.Analysis.MatrixSubalgebraUnitaryCorrection
public import ThomGame.Analysis.MatrixCommutantAveraging
public import ThomGame.Analysis.MatrixPolarCompletionDistance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} [NeZero d]

/-- Sharp polar-completion distance inside the prescribed algebra. -/
theorem exists_subalgebra_unitary_abs_distance (A : StarSubalgebra ℂ (CMatrix d))
    {X : CMatrix d} (hX : X ∈ A) :
    ∃ U : UnitaryMatrix d, U.val ∈ A ∧ hsNorm (X - U.val) ≤ hsNorm (matrixRectAbs X - 1) := by
  have hne : ({U : CMatrix d | U ∈ A ∧ U ∈ unitary (CMatrix d)}).Nonempty :=
    ⟨1, A.one_mem, (unitary (CMatrix d)).one_mem⟩
  have hcont : Continuous (fun Y : CMatrix d => hsNorm (X - Y)) :=
    continuous_hsNorm.comp (continuous_const.sub continuous_id)
  obtain ⟨W, hW, hmin⟩ := (matrixSubalgebra_unitaries_isCompact A).exists_isMinOn hne hcont.continuousOn
  have hsub : {Y : CMatrix d | Y ∈ A ∧ IsUnit Y} ⊆
      {Y : CMatrix d | hsNorm (X - W) ≤ hsNorm (X - Y) + hsNorm (matrixRectAbs Y - 1)} := by
    intro Y hY
    let V : UnitaryMatrix d := ⟨matrixRectPolar Y, matrixRectPolar_mem_unitary_of_isUnit hY.2⟩
    have hV : V.val ∈ A := matrixRectPolar_mem_subalgebra A hY.1
    have hdist : hsNorm (Y - V.val) = hsNorm (matrixRectAbs Y - 1) := by
      calc
        _ = hsNorm (V.val * (matrixRectAbs Y - 1)) := by
          congr 1
          rw [mul_sub, mul_one]
          exact congrArg (fun Z => Z - V.val) (matrixRectPolar_mul_abs Y).symm
        _ = _ := hsNorm_unitary_mul V _
    calc
      hsNorm (X - W) ≤ hsNorm (X - V.val) := hmin ⟨hV, V.property⟩
      _ ≤ hsNorm (X - Y) + hsNorm (Y - V.val) := by
        have h := hsNorm_add_le (X - Y) (Y - V.val)
        rwa [sub_add_sub_cancel] at h
      _ = _ := by rw [hdist]
  have habs : Continuous (matrixRectAbs : CMatrix d → CMatrix d) := CFC.continuous_abs
  have hc : IsClosed {Y : CMatrix d |
      hsNorm (X - W) ≤ hsNorm (X - Y) + hsNorm (matrixRectAbs Y - 1)} :=
    isClosed_le continuous_const (hcont.add (continuous_hsNorm.comp (habs.sub continuous_const)))
  have h := closure_minimal hsub hc (matrixSubalgebra_mem_closure_isUnit A hX)
  exact ⟨⟨W, hW.2⟩, hW.1, by simpa only [Set.mem_ofPred_eq, sub_self, hsNorm_zero, zero_add] using h⟩

theorem hsNorm_sub_sq_trace (X Y : CMatrix d) :
    hsNorm (X - Y)^2 = hsNorm X^2 + hsNorm Y^2 - 2 * (normalizedTrace (star X * Y)).re := by
  have h := rectHSNorm_sub_sq d X Y
  rw [matrixTraceReal_gram, matrixTraceReal_gram] at h
  simpa only [matrixTraceReal, ← normalizedTrace_re, rectHSNorm_eq_hsNorm, Matrix.star_eq_conjTranspose] using h

theorem expectation_pythagorean (A : StarSubalgebra ℂ (CMatrix d))
    (X Y : CMatrix d) (hY : Y ∈ A) :
    hsNorm (X - Y)^2 = hsNorm (X - matrixTraceProjection A X)^2 +
      hsNorm (matrixTraceProjection A X - Y)^2 := by
  let P := matrixTraceProjection A X
  have h1 := congrArg Complex.re (matrixTraceProjection_pairing A X Y hY)
  have h2 := congrArg Complex.re (matrixTraceProjection_pairing A X P (matrixTraceProjection_mem A X))
  change (normalizedTrace (star Y * P)).re = (normalizedTrace (star Y * X)).re at h1
  change (normalizedTrace (star P * P)).re = (normalizedTrace (star P * X)).re at h2
  rw [normalizedTrace_gram, Complex.ofReal_re] at h2
  change hsNorm (X - Y)^2 = hsNorm (X - P)^2 + hsNorm (P - Y)^2
  rw [hsNorm_sub_comm X Y, hsNorm_sub_comm X P, hsNorm_sub_comm P Y,
    hsNorm_sub_sq_trace, hsNorm_sub_sq_trace, hsNorm_sub_sq_trace]
  linarith

theorem abs_distance_sq_le_defect (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (matrixRectAbs X - 1)^2 ≤ 1 - hsNorm X^2 := by
  have hgram : Xᴴ * X ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg X)).mp
    rw [CStarRing.norm_star_mul_self]
    change matrixOpNorm X * matrixOpNorm X ≤ 1
    nlinarith [show 0 ≤ matrixOpNorm X from norm_nonneg X]
  have hm := matrixTraceReal_mono d (matrixRectAbs_ge_gram_of_gram_le_one hgram)
  rw [matrixTraceReal_gram] at hm
  have hn : hsNorm (matrixRectAbs X) = hsNorm X := rectHSNorm_rectAbs d X
  have hs : star (matrixRectAbs X) = matrixRectAbs X := (matrixRectAbs_nonneg X).isSelfAdjoint.star_eq
  rw [hsNorm_sub_sq_trace, hn, hsNorm_one, hs, mul_one]
  simp only [rectHSNorm_eq_hsNorm, matrixTraceReal, ← normalizedTrace_re] at hm
  nlinarith

/-- The estimate (1.10) used twice in Section 4, with its sharp sqrt(2) constant. -/
theorem exists_unitary_near_expectation (A : StarSubalgebra ℂ (CMatrix d))
    (V : UnitaryMatrix d) :
    ∃ U : UnitaryMatrix d, U.val ∈ A ∧
      hsNorm (V.val - U.val) ≤ Real.sqrt 2 * hsNorm (V.val - matrixTraceProjection A V.val) := by
  let X := matrixTraceProjection A V.val
  obtain ⟨U, hU, hdist⟩ := exists_subalgebra_unitary_abs_distance A (matrixTraceProjection_mem A V.val)
  have hX : matrixOpNorm X ≤ 1 :=
    (matrixTraceProjection_matrixOpNorm_le A V.val).trans (matrixOpNorm_unitary_le V)
  have hsq := mul_self_le_mul_self (hsNorm_nonneg (X - U.val)) hdist
  simp only [← pow_two] at hsq
  have hp := expectation_pythagorean A V.val U.val hU
  have hp0 := expectation_pythagorean A V.val 0 A.zero_mem
  simp only [sub_zero, hsNorm_unitary, one_pow] at hp0
  have he := abs_distance_sq_le_defect X hX
  refine ⟨U, hU, ?_⟩
  apply (sq_le_sq₀ (hsNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (hsNorm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change hsNorm (V.val - U.val)^2 = hsNorm (V.val - X)^2 + hsNorm (X - U.val)^2 at hp
  change 1 = hsNorm (V.val - X)^2 + hsNorm X^2 at hp0
  nlinarith

/-- Approximate a unitary with small commutators by a unitary in the commutant. -/
theorem exists_unitary_in_commutant_close (B : StarSubalgebra ℂ (CMatrix d))
    (V : UnitaryMatrix d) {ε : ℝ} (hε : 0 ≤ ε)
    (hcomm : ∀ b : CMatrix d, b ∈ B → matrixOpNorm b ≤ 1 →
      hsNorm (V.val * b - b * V.val) ≤ ε) :
    ∃ U : UnitaryMatrix d, U.val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)) ∧
      hsNorm (V.val - U.val) ≤ Real.sqrt 2 * ε := by
  have he := matrixCommutantProjection_error_le B V.val ε (fun W => by
    rw [hsNorm_sub_comm]
    exact hcomm _ W.val.property (matrixOpNorm_unitary_le (matrixSubalgebraUnitary B W)))
  obtain ⟨U, hU, hdist⟩ := exists_unitary_near_expectation
    (StarSubalgebra.centralizer ℂ (B : Set (CMatrix d))) V
  exact ⟨U, hU, hdist.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 2))⟩

end PolyCounterexample.Normalization
