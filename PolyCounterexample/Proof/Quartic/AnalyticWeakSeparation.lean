module

public import PolyCounterexample.Spec.AnalyticWeakSeparation
public import PolyCounterexample.Proof.Algebra.AnalyticSeminorms
public import PolyCounterexample.Proof.Quartic.ContinuousTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- The continuous trace induced on the analytic free algebra at unit radius. -/
def analyticTrace : AnalyticFreeAlgebra →L[ℂ] ℂ :=
  completedTrace.comp
    { toLinearMap := Analytic.atUnitRadius.toAlgHom.toLinearMap
      cont := Analytic.atUnitRadius_continuous }

@[simp] theorem analyticTrace_polynomial (p : MultiPolynomial 37 ℂ) :
    analyticTrace (Analytic.ofPolynomial p) = quarticWitnessTrace p := by
  change completedTrace (Analytic.atUnitRadius (Analytic.ofPolynomial p)) = _
  rw [Analytic.atUnitRadius_ofPolynomial,completedTrace_polynomial]

theorem analyticTrace_square (p : AnalyticFreeAlgebra) : 0 ≤ (analyticTrace (star p*p)).re := by
  change 0 ≤ (completedTrace (Analytic.atUnitRadius (star p*p))).re
  rw [map_mul,map_star]
  exact completedTrace_square _

theorem analyticTrace_commutator (p q : AnalyticFreeAlgebra) : analyticTrace (p*q-q*p) = 0 := by
  change completedTrace (Analytic.atUnitRadius (p*q-q*p)) = 0
  rw [map_sub,map_mul,map_mul]
  exact completedTrace_commutator _ _

def weakAnalyticTrace : WeakAnalyticFreeAlgebra →L[ℂ] ℂ where
  __ := analyticTrace.toLinearMap.comp (toWeakSpace ℂ AnalyticFreeAlgebra).symm.toLinearMap
  cont := WeakBilin.eval_continuous _ analyticTrace

theorem weakAnalyticTrace_apply (p : AnalyticFreeAlgebra) :
    weakAnalyticTrace (toWeakSpace ℂ AnalyticFreeAlgebra p) = analyticTrace p := rfl

theorem analyticTrace_squares {p : AnalyticFreeAlgebra} (hp : p ∈ analyticSquares) :
    0 ≤ (analyticTrace p).re := by
  obtain ⟨ps,rfl⟩ := hp
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,map_add,Complex.add_re]
    exact add_nonneg (analyticTrace_square p) ih

theorem analyticTrace_cyclic {p : AnalyticFreeAlgebra} (hp : p ∈ analyticCyclic) : analyticTrace p = 0 := by
  have he : analyticCyclic ≤ LinearMap.ker analyticTrace.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro p ⟨a,b,rfl⟩
    exact analyticTrace_commutator a b
  exact he hp

theorem weakAnalyticTrace_cyclic_closure {p : WeakAnalyticFreeAlgebra}
    (hp : p ∈ closure weakAnalyticCyclic) : weakAnalyticTrace p = 0 := by
  apply closure_minimal (s := weakAnalyticCyclic)
    (t := {p | weakAnalyticTrace p = 0}) _ (isClosed_eq weakAnalyticTrace.continuous continuous_const) hp
  rintro p ⟨a,ha,rfl⟩
  exact analyticTrace_cyclic ha

open scoped Pointwise in
theorem weakAnalyticTrace_closure_nonnegative {p : WeakAnalyticFreeAlgebra}
    (hp : p ∈ closure (weakAnalyticSquares+closure weakAnalyticCyclic)) : 0 ≤ (weakAnalyticTrace p).re := by
  apply closure_minimal (s := weakAnalyticSquares+closure weakAnalyticCyclic)
    (t := {p | 0 ≤ (weakAnalyticTrace p).re}) _
    (isClosed_le continuous_const (Complex.continuous_re.comp weakAnalyticTrace.continuous)) hp
  rintro p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_add.mp hp
  change 0 ≤ (weakAnalyticTrace (a+b)).re
  rw [map_add,weakAnalyticTrace_cyclic_closure hb,add_zero]
  obtain ⟨a,ha,rfl⟩ := ha
  exact analyticTrace_squares ha

/-- The analytic trace gives the required weak separation for the negative quartic witnesses. -/
theorem analytic_weak_separation : AnalyticWeakSeparation := by
  intro ε hε hε1 hp
  have hn := weakAnalyticTrace_closure_nonnegative hp
  rw [weakAnalyticTrace_apply,analyticTrace_polynomial,quarticWitnessTrace_perturb,fFour_group_negative] at hn
  norm_num at hn
  linarith

end PolyCounterexample.Quartic
