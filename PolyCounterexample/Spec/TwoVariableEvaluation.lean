module

public import PolyCounterexample.Spec.TwoVariable

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

/-- Evaluate a two-variable polynomial at an ordered pair in a rational algebra. -/
def evalPair {A : Type*} [Ring A] [Algebra ℚ A] (x y : A) : Polynomial2 →ₐ[ℚ] A :=
  multiEval ![x,y]

end PolyCounterexample.TwoVariable
