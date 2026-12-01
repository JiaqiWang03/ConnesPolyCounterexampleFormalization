module

public import PolyCounterexample.Spec.CenterInvariance
public import ThomGame.Analysis.MatrixSubalgebraConditionalMedian
public import ThomGame.Analysis.MatrixUnitaryPullbackBlocks
public import ThomGame.Analysis.MatrixNearInclusion

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

/-- The residual bound after `l` lazy Markov iterations. -/
def mixingBeta (lam r : ℝ) (l : ℕ) : ℝ := Real.sqrt ((1 - lam)^l + r / lam)

/-- The one-sided mixing error after `l` filtering and `n` averaging steps. -/
def mixingError (lam r : ℝ) (l n : ℕ) : ℝ :=
  let β := mixingBeta lam r l
  Real.sqrt ((1 - lam / 2)^n) + Real.sqrt ((2 * l * r + 4 * β) / lam) + n * Real.sqrt β

/-- `lem:onesidedmixing`, for both orientations of the one-sided walk. -/
def OneSidedMixing : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ), 0 < lam → lam < 1 → 0 ≤ r → MatrixSpectralInput V lam r →
    ∀ l n : ℕ, 1 ≤ l → 1 ≤ n →
      max (matrixMixedNorm (forwardAverage V ^ n - matrixLazyMarkov V ^ l))
          (matrixMixedNorm (forwardAverage (fun j ↦ (V j)⁻¹) ^ n - matrixLazyMarkov V ^ l))
        ≤ mixingError lam r l n

/-- `cor:centralfilter`. Both norms are restricted to the unit ball of the center. -/
def CentralFilter : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ), 0 < lam → lam < 1 → 0 ≤ r → MatrixSpectralInput V lam r →
    ∀ (l n : ℕ), 1 ≤ l → 1 ≤ n → ∀ (η : ℝ), 0 ≤ η →
    ∀ A : StarSubalgebra ℂ (CMatrix d), (∀ j, ConjugateNearInclusion A (V j)⁻¹ η) →
      let b := 2 * mixingError lam r l n + 3 * n * η
      let Z := starSubalgebraCenter A
      let T := matrixLazyMarkov V ^ l
      (∀ z ∈ Z, matrixOpNorm z ≤ 1 → hsNorm (T z - matrixTraceProjection Z (T z)) ≤ b) ∧
      ∀ ζ : ℝ, 0 < ζ → ζ < 1 → l * mixingBeta lam r l + b ≤ ζ^12 / 2^42 →
        ∃ C : StarSubalgebra ℂ (CMatrix d), C ≤ Z ∧
          ∀ z ∈ Z, matrixOpNorm z ≤ 1 → hsNorm (T z - matrixTraceProjection C z) ≤ b + ζ

/-- `cor:mediancomparison`. The unique median and hence the bounded transform are fixed
before quantifying over the conjugating unitaries. -/
def MedianComparison : Prop :=
  ∀ (d : ℕ) [NeZero d] (A C : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks A), C ≤ starSubalgebraCenter A →
    let median := fun M : CMatrix d ↦ M ∈ C ∧ M.PosDef ∧
      matrixTraceProjection C (matrixBoundedScale (matrixSubalgebraScale A Q) M) =
        (1 / 2 : ℂ) • (1 : CMatrix d)
    ∃ M : CMatrix d, median M ∧ (∀ M', median M' → M' = M) ∧
      let F := matrixBoundedScale (matrixSubalgebraScale A Q) M
      ∀ U : UnitaryMatrix d, (∀ X ∈ C, U.val * X = X * U.val) →
        ∀ ν : ℝ, 0 ≤ ν → MatrixNearInclusion (matrixUnitaryPullbackAlgebra A U) A ν →
          hsNorm (U.valᴴ * F * U.val - F) ≤ Real.sqrt 2 * ν ∧
          MatrixNearInclusion A (matrixUnitaryPullbackAlgebra A U)
            (2 * Real.sqrt (ν^2 + 8 * hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d))))

/-- `thm:normalization`: there is no auxiliary algebra in the spectral hypothesis. -/
def QuantitativeNormalization : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m], m ≤ 512 →
    ∀ (A : StarSubalgebra ℂ (CMatrix d)) (V : Fin m → UnitaryMatrix d),
      MatrixSpectralInput V (2^9)⁻¹ (2^10000)⁻¹ →
      (∀ j, ConjugateNearInclusion A (V j)⁻¹ (2^800)⁻¹) →
      ∀ j, ConjugateNearInclusion A (V j) (2^20)⁻¹

end PolyCounterexample.Blueprint
