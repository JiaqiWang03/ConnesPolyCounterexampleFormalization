module

public import PolyCounterexample.Proof.Algebra.MultiStar
public import PolyCounterexample.Spec.MultiDegree
public import ThomGame.Analysis.NormalizedHilbertSchmidt

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The complex span of additive commutators in the free algebra. -/
def multiCyclicSpan (n : ℕ) : Submodule ℂ (MultiPolynomial n ℂ) :=
  Submodule.span ℂ {p | ∃ a b : MultiPolynomial n ℂ, p = a*b-b*a}

/-- A real affine linear polynomial, viewed with complex coefficients. -/
def realAffinePolynomial {n : ℕ} (a : ℝ) (b : Fin n → ℝ) : MultiPolynomial n ℂ :=
  MonoidAlgebra.single 1 (a:ℂ)+∑ i, (b i:ℂ) • multiVariable i

/-- Proposition A.9, with the full complex cyclic span and real affine squares. -/
def DegreeThreeMinimality (n : ℕ) : Prop :=
  ∀ p : MultiPolynomial n ℂ, star p = p → MultiDegreeLE p 3 →
    (∀ (d : ℕ) [NeZero d] (xs : Fin n → ThomGame.Analysis.CMatrix d),
      (∀ i, star (xs i) = xs i) →
      0 ≤ (ThomGame.Analysis.normalizedTrace (multiEval (R := ℂ) xs p)).re) →
    ∃ (m : ℕ) (a : Fin m → ℝ) (b : Fin m → Fin n → ℝ),
      p-∑ j, (realAffinePolynomial (a j) (b j))^2 ∈ multiCyclicSpan n

end PolyCounterexample
