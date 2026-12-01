module

public import PolyCounterexample.Spec.Evaluation
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The free noncommutative polynomial algebra on six complex generators. -/
abbrev ComplexPolynomial := NCPolynomial ℂ

/-- The unchanged integer polynomial included in the complex free algebra. -/
def complexify : NCPolynomial ℤ →+* ComplexPolynomial :=
  MonoidAlgebra.mapRingHom Word (Int.castRingHom ℂ)

/-- The original integer polynomial with complex coefficients. -/
def fComplex : ComplexPolynomial := complexify f

/-- The `j`-th variable in the six-generator complex free algebra. -/
def complexVariable (j : Fin 6) : ComplexPolynomial := MonoidAlgebra.single (FreeMonoid.of j) 1

/-- A complex scalar viewed as a constant free polynomial. -/
def complexConstant (z : ℂ) : ComplexPolynomial := algebraMap ℂ ComplexPolynomial z

/-- The Hermitian square `a* a` in the six-generator algebra. -/
def hermitianSquare (a : ComplexPolynomial) : ComplexPolynomial := adjoint a*a

/-- The localizing term enforcing one contractive generator. -/
def localizingSquare (jb : Fin 6 × ComplexPolynomial) : ComplexPolynomial :=
  adjoint jb.2*(1-complexVariable jb.1^2)*jb.2

/-- Formula (1.4): arbitrary finite sums over the complex free algebra. -/
def contractionQuadraticModule : Set ComplexPolynomial :=
  {p | ∃ (as : List ComplexPolynomial) (bs : List (Fin 6 × ComplexPolynomial)),
    p = (as.map hermitianSquare).sum + (bs.map localizingSquare).sum}

/-- The full complex linear span of additive commutators. -/
def commutatorSpan : Submodule ℂ ComplexPolynomial :=
  Submodule.span ℂ {c | ∃ a b : ComplexPolynomial, c = a*b-b*a}

open scoped Pointwise in
/-- Corollary 5.12, including all real perturbations in [0,1). -/
def QuadraticSeparation : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
    fComplex+complexConstant (ε : ℂ) ∉ contractionQuadraticModule+(commutatorSpan : Set ComplexPolynomial)

end PolyCounterexample
