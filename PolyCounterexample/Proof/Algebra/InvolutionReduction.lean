module

public import PolyCounterexample.Spec.Readout
public import PolyCounterexample.Proof.Algebra.Evaluation
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample

/-- Cancel adjacent equal letters; valid only at involution substitutions. -/
def involutionReduceList : List (Fin 6) → List (Fin 6)
  | [] => []
  | i :: w => match involutionReduceList w with
    | [] => [i]
    | j :: v => if i = j then v else i :: j :: v

/-- Reduces a word using the six involution relations. -/
def involutionReduce (w : Word) : Word :=
  FreeMonoid.ofList (involutionReduceList (FreeMonoid.toList w))

/-- List reduction preserves evaluation at involutions. -/
theorem involutionReduceList_sound {A : Type*} [Monoid A] (xs : Fin 6 → A)
    (hsq : ∀ i, xs i * xs i = 1) (w : List (Fin 6)) :
    ((involutionReduceList w).map xs).prod = (w.map xs).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    simp only [involutionReduceList]
    generalize involutionReduceList w = reduced
    cases reduced with
    | nil => simp
    | cons j v =>
      by_cases hij : i = j
      · subst j
        simp [← mul_assoc, hsq]
      · simp [hij]

/-- Word reduction preserves evaluation at involutions. -/
theorem involutionReduce_sound {A : Type*} [Monoid A] (xs : Fin 6 → A)
    (hsq : ∀ i, xs i * xs i = 1) (w : Word) :
    FreeMonoid.lift xs (involutionReduce w) = FreeMonoid.lift xs w := by
  rw [involutionReduce, FreeMonoid.lift_ofList, FreeMonoid.lift_apply]
  exact involutionReduceList_sound xs hsq _

/-- Equal reduced words give equal evaluations at involutions. -/
theorem eval_eq_of_involutionReduce_eq {A : Type*} [Monoid A] (xs : Fin 6 → A)
    (hsq : ∀ i, xs i * xs i = 1) (w u : Word)
    (h : involutionReduce w = involutionReduce u) :
    FreeMonoid.lift xs w = FreeMonoid.lift xs u := by
  rw [← involutionReduce_sound xs hsq w, ← involutionReduce_sound xs hsq u, h]

/-- Computes the involution reduction of the signal expression. -/
theorem signal_reduction : involutionReduce Readout.signal = omega := by decide

/-- The signal word `omega` is already involution-reduced. -/
theorem omega_reduced : involutionReduce omega = omega := by decide

/-- Evaluation of the signal word agrees with evaluation of its reduced form. -/
theorem eval_signal {A : Type*} [Monoid A] (xs : Fin 6 → A)
    (hsq : ∀ i, xs i * xs i = 1) :
    FreeMonoid.lift xs Readout.signal = FreeMonoid.lift xs omega :=
  eval_eq_of_involutionReduce_eq xs hsq _ _ (signal_reduction.trans omega_reduced.symm)

/-- Strip matching endpoints and retain the removed prefix as a conjugator.
The finite certificate below is checked independently by adjacent cancellation. -/
def stripEndpoints : ℕ → List (Fin 6) → List (Fin 6) × List (Fin 6)
  | 0, w => ([], w)
  | _ + 1, [] => ([], [])
  | n + 1, i :: tail => match tail.reverse with
    | [] => ([], [i])
    | j :: middle => if i = j then
        let result := stripEndpoints n middle.reverse
        (i :: result.1, result.2)
      else ([], i :: tail)

/-- The conjugating word used to transport a penalty to retained form. -/
def penaltyConjugator (w : Word) : Word :=
  let reduced := (involutionReduce w).toList
  FreeMonoid.ofList (stripEndpoints reduced.length reduced).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- Every penalty word has a retained conjugate with an explicit conjugator. -/
theorem retained_conjugacy_certificate (i : Fin 15) :
    involutionReduce (retainedRelator i) =
      involutionReduce (penaltyConjugator (retainedRelator i) * retainedPenalty i *
        star (penaltyConjugator (retainedRelator i))) := by
  fin_cases i <;> decide

/-- Evaluation identifies each penalty with its retained conjugate. -/
theorem eval_retained_conjugate {A : Type*} [Monoid A] [StarMul A]
    (xs : Fin 6 → A) (hsq : ∀ i, xs i * xs i = 1)
    (hsa : ∀ i, star (xs i) = xs i) (i : Fin 15) :
    FreeMonoid.lift xs (retainedRelator i) =
      FreeMonoid.lift xs (penaltyConjugator (retainedRelator i)) *
      FreeMonoid.lift xs (retainedPenalty i) *
      star (FreeMonoid.lift xs (penaltyConjugator (retainedRelator i))) := by
  rw [eval_eq_of_involutionReduce_eq xs hsq _ _ (retained_conjugacy_certificate i),
    map_mul, map_mul, eval_word_star xs hsa]

end PolyCounterexample
