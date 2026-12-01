module

public import PolyCounterexample.Proof.Algebra.MultiStar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The Hermitian square `a* a` in the free complex algebra. -/
def multiHermitianSquare {n : ℕ} (a : MultiPolynomial n ℂ) : MultiPolynomial n ℂ := star a*a

/-- The localizing term enforcing one contractive coordinate. -/
def multiLocalizingSquare {n : ℕ} (jb : Fin n × MultiPolynomial n ℂ) : MultiPolynomial n ℂ :=
  star jb.2*(1-multiVariable jb.1^2)*jb.2

/-- Formula (1.4) in any number of generators, over the full complex free algebra. -/
def multiContractionQuadraticModule (n : ℕ) : Set (MultiPolynomial n ℂ) :=
  {p | ∃ (as : List (MultiPolynomial n ℂ)) (bs : List (Fin n × MultiPolynomial n ℂ)),
    p = (as.map multiHermitianSquare).sum+(bs.map multiLocalizingSquare).sum}

/-- The complex span of additive commutators in the `n`-generator free algebra. -/
def multiCommutatorSpan (n : ℕ) : Submodule ℂ (MultiPolynomial n ℂ) :=
  Submodule.span ℂ {c | ∃ a b : MultiPolynomial n ℂ, c = a*b-b*a}

end PolyCounterexample
