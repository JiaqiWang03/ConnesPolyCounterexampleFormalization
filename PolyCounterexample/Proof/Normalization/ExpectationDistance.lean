module

public import PolyCounterexample.Spec.CenterInvariance
public import PolyCounterexample.Proof.Normalization.ForwardAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d : ℕ} [NeZero d]

/-- The linear residual between a matrix and its conditional expectation onto `A`. -/
def expectationResidual (A : StarSubalgebra ℂ (CMatrix d)) : CMatrix d →ₗ[ℂ] CMatrix d :=
  LinearMap.id - matrixTraceProjection A

theorem expectationResidual_apply (A : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    expectationResidual A X = X - matrixTraceProjection A X := rfl

theorem expectationResidual_contract (A : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    hsNorm (expectationResidual A X) ≤ hsNorm X := by
  have hp := expectation_pythagorean A X 0 A.zero_mem
  simp only [sub_zero] at hp
  change hsNorm (X - matrixTraceProjection A X) ≤ hsNorm X
  nlinarith [sq_nonneg (hsNorm (matrixTraceProjection A X)), hsNorm_nonneg X, hsNorm_nonneg (X - matrixTraceProjection A X)]

/-- Bound distance from the center by the residuals for the algebra and its commutant. -/
theorem center_distance_le (A : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    hsNorm (expectationResidual (starSubalgebraCenter A) X) ≤
      hsNorm (expectationResidual A X) +
      hsNorm (expectationResidual (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))) X) := by
  let C := StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))
  let Y := matrixTraceProjection C X
  have hY : Y ∈ C := matrixTraceProjection_mem C X
  have hZ : matrixTraceProjection A Y ∈ starSubalgebraCenter A := by
    apply (mem_starSubalgebraCenter_iff A _).mpr
    refine ⟨matrixTraceProjection_mem A Y, ?_⟩
    intro a ha
    rw [← matrixTraceProjection_mul_left A a Y ha, ← matrixTraceProjection_mul_right A Y a ha]
    exact congrArg (matrixTraceProjection A) ((mem_matrixSubalgebraCommutant_iff A Y).mp hY a ha)
  have hp := matrixTraceProjection_bestApproximation (starSubalgebraCenter A) X (matrixTraceProjection A Y) hZ
  have htri := hsNorm_add_le (X - matrixTraceProjection A X)
    (matrixTraceProjection A X - matrixTraceProjection A Y)
  rw [sub_add_sub_cancel, ← map_sub] at htri
  have hc := matrixTraceProjection_hsNorm_le A (X - Y)
  change hsNorm (X - matrixTraceProjection (starSubalgebraCenter A) X) ≤
    hsNorm (X - matrixTraceProjection A X) + hsNorm (X - Y)
  linarith

variable {m : ℕ} [NeZero m]

/-- A linear observable bounded on all conjugates is bounded on their average. -/
theorem observable_mean_bound (U : Fin m → UnitaryMatrix d) (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (X : CMatrix d) {c : ℝ} (h : ∀ j, hsNorm (F (matrixUnitaryConjugation (U j) X)) ≤ c) :
    hsNorm (F (conjugationMean U X)) ≤ c := by
  rw [conjugationMean_apply, map_smul, map_sum, hsNorm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  have hs : hsNorm (∑ j, F (matrixUnitaryConjugation (U j) X)) ≤ (m : ℝ) * c := by
    calc
      _ ≤ ∑ j, hsNorm (F (matrixUnitaryConjugation (U j) X)) := hsNorm_finset_sum_le _ _
      _ ≤ ∑ _j : Fin m, c := Finset.sum_le_sum (fun j _ => h j)
      _ = _ := by simp
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg m))).trans_eq (inv_mul_cancel_left₀ hm c)

theorem observable_average_bound (U : Fin m → UnitaryMatrix d) (F : CMatrix d →ₗ[ℂ] CMatrix d)
    (X : CMatrix d) {c : ℝ} (hX : hsNorm (F X) ≤ c)
    (h : ∀ j, hsNorm (F (matrixUnitaryConjugation (U j) X)) ≤ c) :
    hsNorm (F (forwardAverage U X)) ≤ c := by
  rw [forwardAverage_apply, map_smul, map_add, hsNorm_smul,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have hb := (hsNorm_add_le (F X) (F (conjugationMean U X))).trans
    (add_le_add hX (observable_mean_bound U F X h))
  linarith

theorem nearInclusion_average_step (A : StarSubalgebra ℂ (CMatrix d)) (U : Fin m → UnitaryMatrix d)
    {η : ℝ} (hη : 0 ≤ η) (hU : ∀ j, ConjugateNearInclusion A (U j) η)
    (a : CMatrix d) (ha : a ∈ A) (hna : matrixOpNorm a ≤ 1) :
    hsNorm (expectationResidual A (forwardAverage U a)) ≤ η := by
  apply observable_average_bound U (expectationResidual A) a
  · simpa only [expectationResidual_apply, matrixTraceProjection_eq_self A a ha, sub_self, hsNorm_zero] using hη
  · intro j
    exact hU j a ha hna

theorem nearInclusion_average_power (A : StarSubalgebra ℂ (CMatrix d)) (U : Fin m → UnitaryMatrix d)
    {η : ℝ} (hη : 0 ≤ η) (hU : ∀ j, ConjugateNearInclusion A (U j) η)
    (a : CMatrix d) (ha : a ∈ A) (hna : matrixOpNorm a ≤ 1) (n : ℕ) :
    hsNorm (expectationResidual A ((forwardAverage U ^ n) a)) ≤ (n : ℝ) * η := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply, expectationResidual_apply,
      matrixTraceProjection_eq_self A a ha, sub_self, hsNorm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    let X := (forwardAverage U ^ n) a
    let Y := matrixTraceProjection A X
    have hY : Y ∈ A := matrixTraceProjection_mem A X
    have hn : matrixOpNorm Y ≤ 1 := (matrixTraceProjection_matrixOpNorm_le A X).trans
      ((forwardAverage_pow_opNorm_le U n a).trans hna)
    have hstep := nearInclusion_average_step A U hη hU Y hY hn
    have he : expectationResidual A (forwardAverage U X) =
        expectationResidual A (forwardAverage U (X - Y)) + expectationResidual A (forwardAverage U Y) := by
      rw [← map_add, ← map_add, sub_add_cancel]
    have hbound := (expectationResidual_contract A (forwardAverage U (X - Y))).trans
      ((forwardAverage_hsNorm_le U (X - Y)).trans ih)
    rw [pow_succ', Module.End.mul_apply]
    change hsNorm (expectationResidual A (forwardAverage U X)) ≤ _
    rw [he]
    have htri := (hsNorm_add_le _ _).trans (add_le_add hbound hstep)
    push_cast
    linarith

end PolyCounterexample.Normalization
