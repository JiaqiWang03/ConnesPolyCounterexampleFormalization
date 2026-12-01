module

public import PolyCounterexample.Spec.Words
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public noncomputable section
namespace PolyCounterexample

abbrev NCPolynomial (R : Type*) [Semiring R] := MonoidAlgebra R Word

/-- Kept symbolic: expanding `M` is infeasible. -/
def J : ℕ := 2 ^ 55226

/-- The symbolic penalty scale in the original polynomial. -/
def M : ℤ := 2 ^ (2 * J + 54)

/-- A single word with an integer coefficient. -/
def monomial (w : Word) (c : ℤ) : NCPolynomial ℤ := MonoidAlgebra.single w c

/-- The paper's formula (2.22), with a parameter for symbolic coefficient calculations. -/
def polynomial (m : ℤ) : NCPolynomial ℤ :=
  -1 + monomial omega 1 + monomial (star omega) 1 +
    m • (penaltyWords.map (fun w =>
      (2 : NCPolynomial ℤ) - monomial w 1 - monomial (star w) 1)).sum

/-- The original counterexample polynomial at the symbolic scale `M`. -/
def f : NCPolynomial ℤ := polynomial M

/-- Expanded coefficient table, with the same order as Appendix C. -/
def terms (m : ℤ) : List (Word × ℤ) :=
  [(1, 30 * m - 1), (omega, 1), (star omega, 1)] ++
    penaltyWords.flatMap (fun w => [(w, -m), (star w, -m)])

/-- The adjoint reverses words and conjugates coefficients. -/
def adjoint {R : Type*} [Semiring R] [StarRing R] (p : NCPolynomial R) : NCPolynomial R :=
  .ofCoeff (Finsupp.equivMapDomain
    ⟨star, star, star_star, star_star⟩ (p.coeff.mapRange star (star_zero R)))

/-- A polynomial is fixed by coefficient conjugation and word reversal. -/
def IsHermitian {R : Type*} [Semiring R] [StarRing R] (p : NCPolynomial R) : Prop :=
  adjoint p = p

/-- Total degree, with degree zero assigned to the zero polynomial. -/
def totalDegree {R : Type*} [Semiring R] (p : NCPolynomial R) : ℕ :=
  p.coeff.support.sup List.length

end PolyCounterexample
