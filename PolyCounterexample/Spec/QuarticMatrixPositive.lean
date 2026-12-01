module

public import PolyCounterexample.Spec.QuarticRepresentative
public import PolyCounterexample.Spec.QuarticEnergy

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis

/-- The unrestricted matrix-positivity assertion of Theorem A.6 for the two
original quartic polynomials and the original symbolic coefficient scale. -/
def QuarticMatrixPositive : Prop := ∀ (d : ℕ) [NeZero d] (xs : Fin 37 → CMatrix d),
  (∀ j, star (xs j) = xs j) →
  ThomGame.Analysis.normalizedTrace (evalGaussian xs fFour) =
    ThomGame.Analysis.normalizedTrace (evalGaussian xs fFlat) ∧
  (3/4 : ℝ) ≤ (ThomGame.Analysis.normalizedTrace (evalGaussian xs fFlat)).re ∧
  (3/4 : ℝ) ≤ (ThomGame.Analysis.normalizedTrace (evalGaussian xs fFour)).re

end PolyCounterexample.Quartic
