module

public import PolyCounterexample.Spec.Evaluation
public import PolyCounterexample.Proof.Algebra.Polynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Evaluation of an integral monomial is integer scalar multiplication by the evaluated word. -/
theorem eval_monomial {A : Type*} [Ring A] (xs : Fin 6 → A) (w : Word) (c : ℤ) :
    eval xs (monomial w c) = c • FreeMonoid.lift xs w :=
  MonoidAlgebra.lift_single _ _ _

/-- Evaluation of a starred word is the star of its evaluation at selfadjoint inputs. -/
theorem eval_word_star {A : Type*} [Monoid A] [StarMul A]
    (xs : Fin 6 → A) (hxs : ∀ i, star (xs i) = xs i) (w : Word) :
    FreeMonoid.lift xs (star w) = star (FreeMonoid.lift xs w) := by
  rw [FreeMonoid.lift_apply, FreeMonoid.lift_apply]
  change ((List.reverse w).map xs).prod = star ((List.map xs w).prod)
  induction w using List.rec with
  | nil => simp
  | cons i w ih =>
    simpa [List.reverse_cons, List.map_append, star_mul, hxs] using
      congrArg (· * xs i) ih

/-- Evaluating the fixed polynomial expresses it through the signal word and penalty terms. -/
theorem eval_polynomial {A : Type*} [Ring A] [StarRing A]
    (xs : Fin 6 → A) (hxs : ∀ i, star (xs i) = xs i) (m : ℤ) :
    eval xs (polynomial m) =
      -1 + FreeMonoid.lift xs omega + star (FreeMonoid.lift xs omega) +
      m • (penaltyWords.map (fun w =>
        2 - FreeMonoid.lift xs w - star (FreeMonoid.lift xs w))).sum := by
  simp [polynomial, map_list_sum, eval_monomial, eval_word_star xs hxs, Function.comp_def,
    map_ofNat]

/-- Evaluation of a word at contractions has norm at most one. -/
theorem word_norm_le_one {A : Type*} [SeminormedRing A] [NormOneClass A]
    (xs : Fin 6 → A) (hxs : ∀ i, ‖xs i‖ ≤ 1) (w : Word) :
    ‖FreeMonoid.lift xs w‖ ≤ 1 := by
  rw [FreeMonoid.lift_apply]
  change ‖(List.map xs w).prod‖ ≤ 1
  induction w using List.rec with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      ‖xs i * (List.map xs w).prod‖ ≤ ‖xs i‖ * ‖(List.map xs w).prod‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hxs i) ih (norm_nonneg _) (by norm_num)
      _ = 1 := one_mul _

end PolyCounterexample
