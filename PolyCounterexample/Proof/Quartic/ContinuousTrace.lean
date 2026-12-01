module

public import PolyCounterexample.Proof.Quartic.Separation
public import PolyCounterexample.Proof.Algebra.CoefficientCompletion
public import PolyCounterexample.Proof.OperatorAlgebra.HermitianTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

theorem multiWord_contraction {n : ℕ} {A : Type*} [NormedRing A] [NormOneClass A]
    (xs : Fin n → A) (hx : ∀ i, ‖xs i‖ ≤ 1) (w : MultiWord n) : ‖FreeMonoid.lift xs w‖ ≤ 1 := by
  rw [FreeMonoid.lift_apply]
  induction w.toList with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hx i) ih (norm_nonneg _) (by norm_num)).trans (by norm_num))

theorem multiEval_norm_le_coeff {n : ℕ} {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]
    (xs : Fin n → A) (hx : ∀ i, ‖xs i‖ ≤ 1) (p : MultiPolynomial n ℂ) :
    ‖multiEval xs p‖ ≤ coefficientNorm p := by
  classical
  rw [multiEval,MonoidAlgebra.lift_apply]
  change ‖∑ w ∈ p.coeff.support, p.coeff w • FreeMonoid.lift xs w‖ ≤ _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro w hw
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (multiWord_contraction xs hx w) (norm_nonneg _)).trans (by simp)

namespace GroupModel

variable {G : Type*} [Group G]

theorem regularTrace_norm_le (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ‖regularTrace T‖ ≤ ‖T‖ := by
  change ‖inner ℂ (delta 1) (T (delta 1))‖ ≤ _
  calc
    _ ≤ ‖delta (1:G)‖*‖T (delta 1)‖ := norm_inner_le_norm _ _
    _ ≤ ‖delta (1:G)‖*(‖T‖*‖delta (1:G)‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = ‖T‖ := by rw [delta_norm,mul_one,one_mul]

end GroupModel

namespace Quartic

open GroupModel UniformSpace

theorem regular_complex_evaluate (p : MultiPolynomial 37 ℂ) :
    regularAlgebra (multiEval groupTuple37 p) = multiEval operatorTuple37 p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    rw [multiEval_single,multiEval_single,map_smul]
    exact congrArg (fun a : QuarticOperator => c • a)
      (FreeMonoid.hom_map_lift regularAlgebra.toMonoidHom groupTuple37 w)

/-- The witness trace is contractive for the coefficient norm. -/
theorem quarticWitnessTrace_norm (p : MultiPolynomial 37 ℂ) : ‖quarticWitnessTrace p‖ ≤ coefficientNorm p := by
  change ‖groupTrace (multiEval groupTuple37 p)‖ ≤ _
  rw [← regularTrace_algebra,regular_complex_evaluate]
  exact (regularTrace_norm_le _).trans (multiEval_norm_le_coeff operatorTuple37 operatorTuple37_norm p)

/-- The quartic witness trace, continuously packaged on the coefficient algebra. -/
def coefficientTrace : CoefficientAlgebra 37 →L[ℂ] ℂ :=
  (quarticWitnessTrace.comp CoefficientAlgebra.ofPolynomial.symm.toLinearMap).mkContinuous 1
    (fun p => by
      change ‖quarticWitnessTrace p‖ ≤ 1*coefficientNorm p
      simpa only [one_mul] using quarticWitnessTrace_norm p)

/-- The unique continuous extension of `coefficientTrace` to the coefficient completion. -/
def completedTrace : CoefficientCompletion 37 →L[ℂ] ℂ := coefficientTrace.fromCompletion

@[simp] theorem completedTrace_coe (p : CoefficientAlgebra 37) :
    completedTrace (p : CoefficientCompletion 37) = quarticWitnessTrace p :=
  ContinuousLinearMap.fromCompletion_apply_coe coefficientTrace p

@[simp] theorem completedTrace_polynomial (p : MultiPolynomial 37 ℂ) :
    completedTrace (CoefficientCompletion.ofPolynomial p) = quarticWitnessTrace p :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

theorem completedTrace_square (p : CoefficientCompletion 37) : 0 ≤ (completedTrace (star p*p)).re := by
  induction p using Completion.induction_on with
  | hp => exact isClosed_le continuous_const (by fun_prop)
  | ih p =>
    rw [CoefficientCompletion.star_coe,← Completion.coe_mul,completedTrace_coe]
    exact quarticWitnessTrace_square p

theorem completedTrace_commutator (p q : CoefficientCompletion 37) : completedTrace (p*q-q*p) = 0 := by
  induction p,q using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih p q =>
    simp only [← Completion.coe_mul,← Completion.coe_sub,completedTrace_coe]
    exact quarticWitnessTrace_commutator p q

end Quartic

end PolyCounterexample
