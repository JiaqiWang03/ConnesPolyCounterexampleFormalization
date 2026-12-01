module

public import PolyCounterexample.Spec.QuarticEnergy
public import PolyCounterexample.Spec.QuarticRepresentative

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis

/-- The large-penalty branch of Theorem A.6, for the original symbolic scale. -/
def QuarticLargePenalty : Prop := ∀ (d : ℕ) [NeZero d] (xs : Fin 37 → CMatrix d),
  (∀ j, star (xs j) = xs j) → 4 ≤ (omegaFlat : ℝ)*quarticRho xs →
  (3/4 : ℝ) ≤ (ThomGame.Analysis.normalizedTrace (evalGaussian xs fFlat)).re ∧
  (3/4 : ℝ) ≤ (ThomGame.Analysis.normalizedTrace (evalGaussian xs fFour)).re

end PolyCounterexample.Quartic
