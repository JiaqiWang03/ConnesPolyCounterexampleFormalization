module

public import PolyCounterexample.Spec.QuarticEvaluation
public import PolyCounterexample.Spec.QuarticCollection
public import PolyCounterexample.Proof.Algebra.CoefficientCompletion
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The completion by absolutely summable coefficient series in 37 generators. -/
abbrev CompletedFreeAlgebra := CoefficientCompletion 37

/-- The completed free algebra equipped with its weak topology. -/
abbrev WeakCompletedFreeAlgebra := WeakSpace ℂ CompletedFreeAlgebra

/-- Finite sums of Hermitian squares in the completed free algebra. -/
def completedSquares : Set CompletedFreeAlgebra :=
  {p | ∃ ps : List CompletedFreeAlgebra, p = (ps.map (fun a => star a*a)).sum}

/-- The complex span of additive commutators in the completed free algebra. -/
def completedCyclic : Submodule ℂ CompletedFreeAlgebra :=
  Submodule.span ℂ {p | ∃ a b : CompletedFreeAlgebra, p = a*b-b*a}

/-- The image of the Hermitian-square sums in the weak-topology space. -/
def weakCompletedSquares : Set WeakCompletedFreeAlgebra :=
  (toWeakSpace ℂ CompletedFreeAlgebra) '' completedSquares

/-- The image of the cyclic span in the weak-topology space. -/
def weakCompletedCyclic : Set WeakCompletedFreeAlgebra :=
  (toWeakSpace ℂ CompletedFreeAlgebra) '' (completedCyclic : Set CompletedFreeAlgebra)

open scoped Pointwise in
/-- Weak separation in the larger algebra of all absolutely summable series. -/
def CompletedWeakSeparation : Prop := ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
  toWeakSpace ℂ CompletedFreeAlgebra
    (CoefficientCompletion.ofPolynomial
      (complexify37 fFour+algebraMap ℂ (MultiPolynomial 37 ℂ) (ε:ℂ))) ∉
    closure (weakCompletedSquares+closure weakCompletedCyclic)

end PolyCounterexample.Quartic
