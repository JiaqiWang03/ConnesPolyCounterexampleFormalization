module

public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The sum of the first five consecutive powers `1 + g + ⋯ + g^4`. -/
def fifthSum (g : A) : A := 1+g+g^2+g^3+g^4

/-- The order-five symmetry obtained by averaging powers of `g`. -/
def fifthSymmetry (g : A) : A := (2/5 : ℂ) • fifthSum g-1

/-- The selector whose smallness forces the fifth-power relation and its symmetry. -/
def unitarySelector (g s : A) : A :=
  (2 : ℂ) • g^2+(2 : ℂ) • (star g)^2+(2 : ℂ) • g+(2 : ℂ) • star g-
    (3 : ℂ) • (1 : A)-(5 : ℂ) • s

end PolyCounterexample.Quartic
