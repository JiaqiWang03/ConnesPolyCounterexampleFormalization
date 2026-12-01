module

public import PolyCounterexample.Spec.ApproximateCommutants
public import PolyCounterexample.Spec.Polynomial
public import PolyCounterexample.Spec.Normalization

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

/-- The algebra-approximation tolerance used in Lemma 5.1. -/
def zetaAlg : ℝ := (2^1700)⁻¹

/-- The spectral reconstruction tolerance induced by `zetaAlg`. -/
def thetaSp : ℝ := CommutantParameters.theta zetaAlg

/-- Original relation tolerance. J and its outer power are kept symbolic. -/
def relationTolerance : ℝ := ((2 : ℝ)^J)⁻¹

/-- The auxiliary iteration count used by the original rigidity argument. -/
def auxiliaryTime : ℕ := 2^55200

/-- The finite-system or integer-system spectral parameter choice. -/
def PaperInput (m : ℕ) (lam C : ℝ) : Prop :=
  (m = 375 ∧ lam = 1/96 ∧ C = 2^80) ∨ (m = 6 ∧ lam = 1/144 ∧ C = 26)

/-- Lemma 5.1 for the two original spectral inputs. -/
def SpectralToleranceBudget : Prop :=
  ∀ (m : ℕ) (lam C : ℝ), PaperInput m lam C →
    relationTolerance ≤ FilteringParameters.epsilon m lam C thetaSp

/-- The two algebra-error bounds at the end of Lemma 5.1. -/
def AlgebraErrorBudget : Prop :=
  3 * zetaAlg ≤ NormalizationParameters.epsilon ∧
    ∀ (m : ℕ) (lam C : ℝ), PaperInput m lam C →
      6 * Real.sqrt (m : ℝ) * zetaAlg ≤ NormalizationParameters.epsilon

end PolyCounterexample.RigidityParameters
