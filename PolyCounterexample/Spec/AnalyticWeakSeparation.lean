module

public import PolyCounterexample.Proof.Algebra.AnalyticFreeAlgebra
public import PolyCounterexample.Spec.QuarticCollection
public import PolyCounterexample.Spec.QuarticEvaluation
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The analytic completion of the free algebra on 37 generators. -/
abbrev AnalyticFreeAlgebra := Analytic.FreeAlgebra 37

/-- The analytic free algebra equipped with its weak topology. -/
abbrev WeakAnalyticFreeAlgebra := WeakSpace ℂ AnalyticFreeAlgebra

/-- Finite sums of Hermitian squares in the analytic free algebra. -/
def analyticSquares : Set AnalyticFreeAlgebra :=
  {p | ∃ ps : List AnalyticFreeAlgebra, p = (ps.map (fun a => star a*a)).sum}

/-- The complex span of additive commutators in the analytic free algebra. -/
def analyticCyclic : Submodule ℂ AnalyticFreeAlgebra :=
  Submodule.span ℂ {p | ∃ a b : AnalyticFreeAlgebra, p = a*b-b*a}

/-- The image of the Hermitian-square sums in the weak-topology space. -/
def weakAnalyticSquares : Set WeakAnalyticFreeAlgebra :=
  (toWeakSpace ℂ AnalyticFreeAlgebra) '' analyticSquares

/-- The image of the cyclic span in the weak-topology space. -/
def weakAnalyticCyclic : Set WeakAnalyticFreeAlgebra :=
  (toWeakSpace ℂ AnalyticFreeAlgebra) '' (analyticCyclic : Set AnalyticFreeAlgebra)

open scoped Pointwise in
/-- Remark A.8 in the completion for the defining analytic coefficient seminorms. -/
def AnalyticWeakSeparation : Prop := ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
  toWeakSpace ℂ AnalyticFreeAlgebra
    (Analytic.ofPolynomial (complexify37 fFour+algebraMap ℂ (MultiPolynomial 37 ℂ) (ε:ℂ))) ∉
    closure (weakAnalyticSquares+closure weakAnalyticCyclic)

end PolyCounterexample.Quartic
