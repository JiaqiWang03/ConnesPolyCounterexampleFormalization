module

public import PolyCounterexample.Spec.QuarticCyclic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- Cast all Gaussian-integer coefficients to complex coefficients. -/
def complexify37 : Polynomial37 →+* MultiPolynomial 37 ℂ :=
  MonoidAlgebra.mapRingHom (MultiWord 37) GaussianInt.toComplex

/-- Evaluate a Gaussian-integer free polynomial at 37 elements of a complex algebra. -/
def evalGaussian {A : Type*} [Ring A] [Algebra ℂ A] (xs : Fin 37 → A) : Polynomial37 →+* A :=
  (multiEval xs).toRingHom.comp complexify37

end PolyCounterexample.Quartic
