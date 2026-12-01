module

public import PolyCounterexample.Proof.Algebra.MultiStarScalar
public import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℚ A]

/-- Rational evaluation of a monomial is scalar multiplication by the evaluated word. -/
theorem ratEval_single (xs : Fin n → A) (w : MultiWord n) (c : ℚ) :
    multiEval xs (MonoidAlgebra.single w c) = c • FreeMonoid.lift xs w :=
  MonoidAlgebra.lift_single _ _ _

/-- Rational evaluation sends each variable to its assigned value. -/
@[simp] theorem ratEval_variable (xs : Fin n → A) (j : Fin n) :
    multiEval (R := ℚ) xs (multiVariable j) = xs j := by
  simp [multiVariable,ratEval_single]

variable [StarRing A] [StarModule ℚ A]

/-- Rational evaluation of a starred word is the star of its evaluation at selfadjoint inputs. -/
theorem ratEval_word_star (xs : Fin n → A) (hxs : ∀ j, star (xs j) = xs j) (w : MultiWord n) :
    FreeMonoid.lift xs (star w) = star (FreeMonoid.lift xs w) := by
  rw [FreeMonoid.lift_apply,FreeMonoid.lift_apply]
  change ((List.reverse w).map xs).prod = star ((List.map xs w).prod)
  induction w using List.rec with
  | nil => simp
  | cons j ws ih =>
    simp only [List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,star_mul,hxs,ih]

/-- Rational evaluation commutes with the star operation at selfadjoint inputs. -/
theorem ratEval_star (xs : Fin n → A) (hxs : ∀ j, star (xs j) = xs j) (p : MultiPolynomial n ℚ) :
    multiEval xs (star p) = star (multiEval xs p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [star_add,map_add,hp,hq]
  | single w c =>
    change multiEval xs (multiAdjoint (MonoidAlgebra.single w c)) = _
    rw [multiAdjoint_single,ratEval_single,ratEval_single,ratEval_word_star xs hxs,star_smul]

end PolyCounterexample
