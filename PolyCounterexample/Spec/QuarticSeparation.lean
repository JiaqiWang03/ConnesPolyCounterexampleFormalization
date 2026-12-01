module

public import PolyCounterexample.Spec.MultiQuadraticModule
public import PolyCounterexample.Spec.QuarticRepresentative
public import PolyCounterexample.Spec.QuarticEvaluation

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open scoped Pointwise

/-- Corollary A.7, with arbitrary complex certificates and all 0 ≤ ε < 1. -/
def QuarticSeparation : Prop := ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ p ∈ [fFlat,fFour],
  complexify37 p+algebraMap ℂ (MultiPolynomial 37 ℂ) (ε : ℂ) ∉
    multiContractionQuadraticModule 37+(multiCommutatorSpan 37 : Set (MultiPolynomial 37 ℂ))

end PolyCounterexample.Quartic
