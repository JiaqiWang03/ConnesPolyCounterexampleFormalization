module

public import ThomGame.Finite.Words
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample

open ThomGame.Word
open scoped BigOperators

/-- Evaluation of a positively replicated letter is the corresponding power. -/
theorem eval_positive_replicate {α G : Type*} [Group G] (xs : α → G) (a : α) (n : ℕ) :
    eval xs (List.replicate n (a, true)) = xs a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    change eval xs ([(a, true)] ++ List.replicate n (a, true)) = _
    rw [eval_append, ih]
    simp [eval, FreeGroup.lift_mk, pow_succ']

/-- The additive root word evaluates to the stated power. -/
theorem additive_root_pow {A G : Type*} [AddMonoid A] [Group G]
    (R : A → G) (hzero : R 0 = 1) (hadd : ∀ a b, R (a + b) = R a * R b)
    (a : A) (n : ℕ) : R a ^ n = R (n • a) := by
  induction n with
  | zero => simp [hzero]
  | succ n ih => rw [pow_succ, ih, succ_nsmul, hadd]

/-- Evaluation turns a list of additive word blocks into the corresponding sum of products. -/
theorem eval_additive_blocks_list {ι α A G : Type*} [AddMonoid A] [Group G]
    (xs : α → G) (R : A → G) (hzero : R 0 = 1) (hadd : ∀ a b, R (a + b) = R a * R b)
    (letter : ι → α) (a : ι → A) (n : ι → ℕ) (hletter : ∀ i, xs (letter i) = R (a i))
    (l : List ι) :
    eval xs (l.flatMap (fun i => List.replicate (n i) (letter i, true))) =
      R ((l.map (fun i => n i • a i)).sum) := by
  induction l with
  | nil => simp [hzero]
  | cons i l ih =>
    simp only [List.flatMap_cons, eval_append, eval_positive_replicate, hletter,
      additive_root_pow R hzero hadd, ih, List.map_cons, List.sum_cons, hadd]

/-- Evaluation of an additive word block expands as a sum over its letters. -/
theorem eval_additive_blocks {r : ℕ} {α A G : Type*} [AddCommMonoid A] [Group G]
    (xs : α → G) (R : A → G) (hzero : R 0 = 1) (hadd : ∀ a b, R (a + b) = R a * R b)
    (letter : Fin r → α) (a : Fin r → A) (n : Fin r → ℕ)
    (hletter : ∀ i, xs (letter i) = R (a i)) :
    eval xs ((List.finRange r).flatMap (fun i => List.replicate (n i) (letter i, true))) =
      R (∑ i, n i • a i) := by
  rw [eval_additive_blocks_list xs R hzero hadd letter a n hletter]
  rw [← List.ofFn_eq_map, List.sum_ofFn]

end PolyCounterexample
