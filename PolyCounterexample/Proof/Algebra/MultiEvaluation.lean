module

public import PolyCounterexample.Proof.Algebra.MultiStar
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Evaluation of a multivariable monomial is scalar multiplication by the evaluated word. -/
theorem multiEval_single (xs : Fin n → A) (w : MultiWord n) (c : ℂ) :
    multiEval xs (MonoidAlgebra.single w c) = c • FreeMonoid.lift xs w :=
  MonoidAlgebra.lift_single _ _ _

/-- Evaluation sends each multivariable polynomial variable to its assigned value. -/
@[simp] theorem multiEval_variable (xs : Fin n → A) (j : Fin n) :
    multiEval (R := ℂ) xs (multiVariable j) = xs j := by
  simp [multiVariable,multiEval_single]

variable [StarRing A] [StarModule ℂ A]

/-- Evaluation of a starred word is the star of its evaluation at selfadjoint inputs. -/
theorem multiEval_word_star (xs : Fin n → A) (hxs : ∀ j, star (xs j) = xs j) (w : MultiWord n) :
    FreeMonoid.lift xs (star w) = star (FreeMonoid.lift xs w) := by
  rw [FreeMonoid.lift_apply,FreeMonoid.lift_apply]
  change ((List.reverse w).map xs).prod = star ((List.map xs w).prod)
  induction w using List.rec with
  | nil => simp
  | cons j ws ih =>
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,star_mul,hxs,ih]

/-- Multivariable evaluation commutes with the star operation at selfadjoint inputs. -/
theorem multiEval_star (xs : Fin n → A) (hxs : ∀ j, star (xs j) = xs j) (p : MultiPolynomial n ℂ) :
    multiEval xs (star p) = star (multiEval xs p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [star_add,map_add,hp,hq]
  | single w c =>
    change multiEval xs (multiAdjoint (MonoidAlgebra.single w c)) = _
    rw [multiAdjoint_single,multiEval_single,multiEval_single,multiEval_word_star xs hxs,star_smul]

end PolyCounterexample
