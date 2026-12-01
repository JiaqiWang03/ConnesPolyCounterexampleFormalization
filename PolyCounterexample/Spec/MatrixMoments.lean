module

public import PolyCounterexample.Spec.OperatorWitness

@[expose] public noncomputable section
open scoped ComplexOrder
namespace PolyCounterexample

/-- Arbitrarily accurate matrix approximation of every initial segment of moments. -/
def MatrixMomentApproximation (t : Word → ℂ) : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε →
    ∃ (d : ℕ) (_ : 0 < d) (xs : Fin 6 → Mat d),
      (∀ j, IsSelfAdjoint (xs j)) ∧ (∀ j, ‖xs j‖ ≤ 1) ∧
      ∀ w : Word, w.length ≤ k → ‖normalizedTrace (FreeMonoid.lift xs w)-t w‖ < ε

/-- The group-algebra moments of the original six operators. -/
def originalMoments (w : Word) : ℂ := GroupModel.regularTrace (FreeMonoid.lift operatorTuple w)

/-- Extend a word-moment function linearly to an integer polynomial. -/
def polynomialMoment (t : Word → ℂ) (p : NCPolynomial ℤ) : ℂ :=
  ∑ w ∈ p.coeff.support, (p.coeff w:ℂ)*t w

/-- The sum of the absolute values of all polynomial coefficients. -/
def momentCoefficientBound (p : NCPolynomial ℤ) : ℝ := ∑ w ∈ p.coeff.support, |(p.coeff w:ℝ)|

/-- The moment tolerance determined by the coefficient mass of `f`. -/
def originalMomentTolerance : ℝ := (momentCoefficientBound f+1)⁻¹

/-- An explicit degree-72 moment obstruction for the original six operators. -/
def OriginalMomentObstruction : Prop :=
  0 < originalMomentTolerance ∧
  ∀ (d : ℕ), 0 < d → ∀ xs : Fin 6 → Mat d,
    (∀ j, IsSelfAdjoint (xs j)) → (∀ j, ‖xs j‖ ≤ 1) →
    ∃ w : Word, w.length ≤ 72 ∧
      originalMomentTolerance ≤ ‖normalizedTrace (FreeMonoid.lift xs w)-originalMoments w‖

end PolyCounterexample
