module

public import PolyCounterexample.Spec.TracialFunctional
public import PolyCounterexample.Proof.Algebra.MultiStar
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public noncomputable section
namespace PolyCounterexample

/-- A one-variable Hermitian polynomial nonnegative on scalar contractions has
nonnegative trace on every selfadjoint contraction in a tracial C*-algebra. -/
def OneVariableMinimality (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (p : MultiPolynomial 1 ℂ), star p = p →
    (∀ t ∈ Set.Icc (-1:ℝ) 1, 0 ≤ (multiEval (R := ℂ) (fun _ : Fin 1 => (t:ℂ)) p).re) →
    ∀ (τ : NormalizedTracialFunctional A) (a : A), IsSelfAdjoint a → ‖a‖ ≤ 1 →
      0 ≤ (τ.trace (multiEval (R := ℂ) (fun _ : Fin 1 => a) p)).re

end PolyCounterexample
