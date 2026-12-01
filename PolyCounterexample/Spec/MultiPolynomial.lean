module

public import Mathlib.Algebra.Star.Free
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Words in `n` noncommuting generators. -/
abbrev MultiWord (n : ℕ) := FreeMonoid (Fin n)

/-- The free noncommutative polynomial algebra on `n` generators. -/
abbrev MultiPolynomial (n : ℕ) (R : Type*) [Semiring R] := MonoidAlgebra R (MultiWord n)

/-- Conjugate coefficients and reverse every monomial. -/
def multiAdjoint {n : ℕ} {R : Type*} [Semiring R] [StarRing R]
    (p : MultiPolynomial n R) : MultiPolynomial n R :=
  .ofCoeff (Finsupp.equivMapDomain ⟨star,star,star_star,star_star⟩
    (p.coeff.mapRange star (star_zero R)))

/-- The `j`-th noncommutative variable. -/
def multiVariable {n : ℕ} {R : Type*} [Semiring R] (j : Fin n) : MultiPolynomial n R :=
  MonoidAlgebra.single (FreeMonoid.of j) 1

/-- Evaluate all variables simultaneously in an `R`-algebra. -/
def multiEval {n : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (xs : Fin n → A) : MultiPolynomial n R →ₐ[R] A :=
  MonoidAlgebra.lift R A _ (FreeMonoid.lift xs)

end PolyCounterexample
