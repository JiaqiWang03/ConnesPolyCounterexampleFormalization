module

public import PolyCounterexample.Spec.MultiPolynomial
public import Mathlib.Analysis.Normed.Group.Rat

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Cast every coefficient of a free polynomial from `ℤ` to `ℚ`. -/
def rationalizePolynomial {n : ℕ} : MultiPolynomial n ℤ →+* MultiPolynomial n ℚ :=
  MonoidAlgebra.mapRingHom (MultiWord n) (Int.castRingHom ℚ)

/-- A rational polynomial is the coefficientwise cast of an integer polynomial. -/
def HasIntegerCoefficients {n : ℕ} (p : MultiPolynomial n ℚ) : Prop :=
  ∃ q : MultiPolynomial n ℤ, rationalizePolynomial q = p

end PolyCounterexample
