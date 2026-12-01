module

public import PolyCounterexample.Spec.FiniteMixing
public import ThomGame.Analysis.StarSubalgebraCenter

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

/-- Uniform distance of the conjugated unit ball to the original algebra. -/
def ConjugateNearInclusion {d : ℕ} [NeZero d] (A : StarSubalgebra ℂ (CMatrix d))
    (V : UnitaryMatrix d) (η : ℝ) : Prop :=
  ∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 →
    hsNorm (matrixUnitaryConjugation V a - matrixTraceProjection A (matrixUnitaryConjugation V a)) ≤ η

/-- Lemma 4.3. The restricted mixed norm is stated pointwise on the center unit ball. -/
def CenterInvarianceEstimate : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (A B : StarSubalgebra ℂ (CMatrix d))
    (V : Fin m → UnitaryMatrix d) (n : ℕ) (η e : ℝ), 1 ≤ n → 0 ≤ η → 0 ≤ e →
    (∀ j, ConjugateNearInclusion A (V j)⁻¹ η) →
    matrixMixedNorm (forwardAverage V ^ n - matrixTraceProjection B) ≤ e →
    matrixMixedNorm (forwardAverage (fun j => (V j)⁻¹) ^ n - matrixTraceProjection B) ≤ e →
    ∀ z : CMatrix d, z ∈ starSubalgebraCenter A → matrixOpNorm z ≤ 1 →
      hsNorm (matrixTraceProjection B z - matrixTraceProjection (starSubalgebraCenter A) (matrixTraceProjection B z)) ≤
        2 * e + 3 * (n : ℝ) * η

end PolyCounterexample
