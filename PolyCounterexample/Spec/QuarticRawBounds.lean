module

public import PolyCounterexample.Spec.QuarticEnergy

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis

/-- The raw-input assertions of A.3–A.4, without any norm restriction. -/
def QuarticRawBounds : Prop := ∀ (d : ℕ) [NeZero d] (xs : Fin 37 → CMatrix d),
  (∀ j, star (xs j) = xs j) →
  (ThomGame.Analysis.normalizedTrace (evalGaussian xs q14)).re = quarticEnergy xs ∧
  0 ≤ quarticRho xs ∧
  (∀ LR ∈ quadraticEquations, hsNorm (matrixShort xs LR.1-matrixShort xs LR.2) ≤ Real.sqrt (quarticRho xs)) ∧
  hsNorm (evalGaussian xs selectorPolynomial) ≤ Real.sqrt (7/13 : ℝ)*Real.sqrt (quarticRho xs) ∧
  (∀ u, hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u)) ≤
    5*Real.sqrt (quarticRho xs))

end PolyCounterexample.Quartic
