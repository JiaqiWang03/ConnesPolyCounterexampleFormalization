module

public import PolyCounterexample.Proof.Algebra.GroupAlgebra
public import PolyCounterexample.Proof.Algebra.InvolutionReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- Evaluation of a word at group units is the group unit at the evaluated word. -/
theorem word_groupUnit (S : Fin 6 → G) (w : Word) :
    FreeMonoid.lift (fun j => groupUnit (S j)) w = groupUnit (FreeMonoid.lift S w) :=
  (FreeMonoid.hom_map_lift groupUnit S w).symm

/-- Evaluation of a reversed word is the inverse of the original word evaluation. -/
theorem word_inverse (S : Fin 6 → G) (hS : ∀ j, S j*S j = 1) (w : Word) :
    FreeMonoid.lift S (star w) = (FreeMonoid.lift S w)⁻¹ := by
  rw [FreeMonoid.lift_apply, FreeMonoid.lift_apply]
  change ((List.reverse w).map S).prod = ((List.map S w).prod)⁻¹
  induction w using List.rec with
  | nil => simp
  | cons j w ih =>
    have hj : (S j)⁻¹ = S j := (eq_inv_of_mul_eq_one_left (hS j)).symm
    simpa [List.reverse_cons, List.map_append, mul_inv_rev, hj] using congrArg (· * S j) ih

/-- A concrete exact group solution supplies a negative polynomial trace.
The enlarged group construction must establish both hypotheses for the specified six elements. -/
theorem group_polynomial_negative (S : Fin 6 → G) (hS : ∀ j, S j*S j = 1)
    (hpen : ∀ w ∈ penaltyWords, FreeMonoid.lift S w = 1)
    (hsig : FreeMonoid.lift S omega ≠ 1) :
    groupTrace (eval (fun j => groupUnit (S j)) f) = -1 := by
  rw [f, eval_polynomial _ (fun j => groupUnit_selfadjoint (hS j))]
  have hp : (penaltyWords.map (fun w =>
      (2 : GroupAlgebra G) - FreeMonoid.lift (fun j => groupUnit (S j)) w -
        star (FreeMonoid.lift (fun j => groupUnit (S j)) w))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    rw [word_groupUnit, hpen w hw, map_one, star_one]
    norm_num
  rw [hp, smul_zero, add_zero, groupTrace_add, groupTrace_add, groupTrace_neg,
    groupTrace_one, groupTrace_star, word_groupUnit, groupTrace_groupUnit hsig, star_zero]
  norm_num

/-- The exact literal penalties follow from the retained readout relators at involutions. -/
theorem literal_penalties_of_exact_relators (S : Fin 6 → G) (hS : ∀ j, S j*S j = 1)
    (hrel : ∀ i : Fin 15, FreeMonoid.lift S (retainedRelator i) = 1) :
    ∀ w ∈ penaltyWords, FreeMonoid.lift S w = 1 := by
  intro w hw
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
  let k : Fin 15 := ⟨i.val, by simpa only [penaltyWords_length] using i.isLt⟩
  have hk : retainedPenalty k = w := hi
  rw [← hk]
  have he := eval_eq_of_involutionReduce_eq S hS _ _ (retained_conjugacy_certificate k)
  rw [hrel, map_mul, map_mul] at he
  have hinv : FreeMonoid.lift S (star (penaltyConjugator (retainedRelator k))) =
      (FreeMonoid.lift S (penaltyConjugator (retainedRelator k)))⁻¹ := word_inverse S hS _
  rw [hinv] at he
  have h := congrArg (fun g =>
      (FreeMonoid.lift S (penaltyConjugator (retainedRelator k)))⁻¹*g*
        FreeMonoid.lift S (penaltyConjugator (retainedRelator k))) he
  simpa [mul_assoc] using h.symm

end PolyCounterexample.GroupModel
