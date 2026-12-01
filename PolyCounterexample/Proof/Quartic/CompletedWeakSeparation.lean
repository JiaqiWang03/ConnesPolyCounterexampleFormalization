module

public import PolyCounterexample.Spec.CompletedWeakSeparation
public import PolyCounterexample.Proof.Quartic.ContinuousTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- The completed trace transported to the weak completed free algebra. -/
def weakCompletedTrace : WeakCompletedFreeAlgebra →L[ℂ] ℂ where
  __ := completedTrace.toLinearMap.comp (toWeakSpace ℂ CompletedFreeAlgebra).symm.toLinearMap
  cont := WeakBilin.eval_continuous _ completedTrace

theorem weakCompletedTrace_apply (p : CompletedFreeAlgebra) :
    weakCompletedTrace (toWeakSpace ℂ CompletedFreeAlgebra p) = completedTrace p := rfl

theorem completedTrace_squares {p : CompletedFreeAlgebra} (hp : p ∈ completedSquares) :
    0 ≤ (completedTrace p).re := by
  obtain ⟨ps,rfl⟩ := hp
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,map_add,Complex.add_re]
    exact add_nonneg (completedTrace_square p) ih

theorem completedTrace_cyclic {p : CompletedFreeAlgebra} (hp : p ∈ completedCyclic) : completedTrace p = 0 := by
  have he : completedCyclic ≤ LinearMap.ker completedTrace.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro p ⟨a,b,rfl⟩
    exact completedTrace_commutator a b
  exact he hp

theorem weakCompletedTrace_cyclic_closure {p : WeakCompletedFreeAlgebra}
    (hp : p ∈ closure weakCompletedCyclic) : weakCompletedTrace p = 0 := by
  apply closure_minimal (s := weakCompletedCyclic)
    (t := {p | weakCompletedTrace p = 0}) _ (isClosed_eq weakCompletedTrace.continuous continuous_const) hp
  rintro p ⟨a,ha,rfl⟩
  exact completedTrace_cyclic ha

open scoped Pointwise in
theorem weakCompletedTrace_closure_nonnegative {p : WeakCompletedFreeAlgebra}
    (hp : p ∈ closure (weakCompletedSquares+closure weakCompletedCyclic)) : 0 ≤ (weakCompletedTrace p).re := by
  apply closure_minimal (s := weakCompletedSquares+closure weakCompletedCyclic)
    (t := {p | 0 ≤ (weakCompletedTrace p).re}) _
    (isClosed_le continuous_const (Complex.continuous_re.comp weakCompletedTrace.continuous)) hp
  rintro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hp
  change 0 ≤ (weakCompletedTrace (a+b)).re
  rw [map_add,weakCompletedTrace_cyclic_closure hb,add_zero]
  obtain ⟨a,ha,rfl⟩ := ha
  exact completedTrace_squares ha

/-- The completed trace separates the negative quartic witnesses from every
positive weakly closed approximation at sufficiently small tolerance. -/
theorem completed_weak_separation : CompletedWeakSeparation := by
  intro ε hε hε1 hp
  have hn := weakCompletedTrace_closure_nonnegative hp
  rw [weakCompletedTrace_apply,completedTrace_polynomial,quarticWitnessTrace_perturb,fFour_group_negative] at hn
  norm_num at hn
  linarith

end PolyCounterexample.Quartic
