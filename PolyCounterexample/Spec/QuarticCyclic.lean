module

public import PolyCounterexample.Spec.Quartic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The Gaussian-integer linear span of additive commutators. -/
def cyclicSpan : Submodule GaussianInt Polynomial37 :=
  Submodule.span GaussianInt {c | ∃ p q : Polynomial37, c = p*q-q*p}

/-- Two polynomials differ by an element of the cyclic span. -/
def CyclicEquivalent (p q : Polynomial37) : Prop := p-q ∈ cyclicSpan

end PolyCounterexample.Quartic
