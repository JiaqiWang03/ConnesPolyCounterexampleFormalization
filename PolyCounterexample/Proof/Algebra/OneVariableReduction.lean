module

public import PolyCounterexample.Proof.Algebra.OneVariablePositivity
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Every one-variable word is a replicated copy of its unique letter. -/
theorem single_word_constant (w : MultiWord 1) : w.toList = List.replicate w.toList.length 0 :=
  List.eq_replicate_of_mem (fun a _ => Subsingleton.elim a 0)

/-- Every one-variable word is fixed by reversal. -/
theorem single_word_star (w : MultiWord 1) : star w = w := by
  change List.reverse w = w
  have he := single_word_constant w
  change w = List.replicate (List.length w) 0 at he
  conv_lhs => rw [he,List.reverse_replicate]
  exact he.symm

/-- Evaluation of a one-variable word is the corresponding power. -/
theorem single_word_evaluate {A : Type*} [Monoid A] (a : A) (w : MultiWord 1) :
    FreeMonoid.lift (fun _ : Fin 1 => a) w = a^w.toList.length := by
  rw [FreeMonoid.lift_apply,single_word_constant,List.map_replicate,List.prod_replicate]
  simp

/-- Converts a one-variable complex polynomial with real coefficients to a real polynomial. -/
def singleRealPolynomial (p : MultiPolynomial 1 ℂ) : Polynomial ℝ :=
  p.coeff.sum (fun w c => Polynomial.monomial w.toList.length c.re)

/-- Every coefficient of a selfadjoint one-variable polynomial is real. -/
theorem single_hermitian_coeff (p : MultiPolynomial 1 ℂ) (hp : star p = p) (w : MultiWord 1) :
    ((p.coeff w).re:ℂ) = p.coeff w := by
  have he := congrArg (fun q : MultiPolynomial 1 ℂ => q.coeff w) hp
  change star (p.coeff (star w)) = p.coeff w at he
  rw [single_word_star] at he
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im he
    simp only [Complex.star_def,Complex.conj_im] at hi
    change 0 = (p.coeff w).im
    linarith

/-- Evaluation of the converted real polynomial agrees with the original evaluation. -/
theorem singleRealPolynomial_evaluate {A : Type*} [Ring A] [Algebra ℂ A]
    (p : MultiPolynomial 1 ℂ) (hp : star p = p) (a : A) :
    Polynomial.aeval a (singleRealPolynomial p) = multiEval (R := ℂ) (fun _ : Fin 1 => a) p := by
  classical
  simp only [singleRealPolynomial,Finsupp.sum,map_sum,Polynomial.aeval_monomial,
    multiEval,MonoidAlgebra.lift_apply,Finsupp.sum,single_word_evaluate,Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  rw [IsScalarTower.algebraMap_apply ℝ ℂ A]
  exact congrArg (algebraMap ℂ A) (single_hermitian_coeff p hp w)

/-- The scalar reduction evaluates to the original one-variable polynomial. -/
theorem singleRealPolynomial_scalar (p : MultiPolynomial 1 ℂ) (hp : star p = p) (t : ℝ) :
    (singleRealPolynomial p).eval t = (multiEval (R := ℂ) (fun _ : Fin 1 => (t:ℂ)) p).re := by
  rw [← singleRealPolynomial_evaluate p hp]
  change (singleRealPolynomial p).eval t =
    (Polynomial.eval₂ (algebraMap ℝ ℂ) (t:ℂ) (singleRealPolynomial p)).re
  have he := Polynomial.eval₂_at_apply (p := singleRealPolynomial p) (algebraMap ℝ ℂ) t
  simpa using congrArg Complex.re he.symm

end PolyCounterexample
