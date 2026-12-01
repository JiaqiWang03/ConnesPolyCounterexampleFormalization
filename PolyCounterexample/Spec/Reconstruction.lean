module

public import ThomGame.Analysis.MatrixScalarMixingError
public import ThomGame.Analysis.MatrixPartitionScalarAlgebra

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

/-- Proposition 3.6. The two norms are the operator-to-normalized-HS norm
and the HS-to-HS norm on each diagonal corner, respectively. -/
def MatrixReconstruction : Prop :=
  ∀ (d : ℕ) [NeZero d] (μ : Type) [Fintype μ] [DecidableEq μ]
    (F : CMatrix d →CP CMatrix d),
    F 1 = 1 →
    (∀ X, ThomGame.Analysis.normalizedTrace (F X) = ThomGame.Analysis.normalizedTrace X) →
    (∀ X Y, ThomGame.Analysis.normalizedTrace (star (F X) * Y) =
      ThomGame.Analysis.normalizedTrace (star X * F Y)) →
    ∀ (E : μ → CMatrix d),
    (∀ i, IsStarProjection (E i)) → (∀ i, E i ≠ 0) →
    Pairwise (fun i j => E i * E j = 0) → (∑ i, E i) = 1 →
    (∀ i j X, F (E i * X * E j) = E i * F X * E j) →
    ∀ (ζ : ℝ), 0 < ζ → ζ < 1 →
    matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ≤ ζ ^ 8 / 2 ^ 96 →
    matrixScalarMixingError E F.toLinearMap ≤ ζ ^ 8 / 2 ^ 96 →
    ∃ A : StarSubalgebra ℂ (CMatrix d),
      (∀ i, E i ∈ A) ∧ matrixMixedNorm (F.toLinearMap - matrixTraceProjection A) ≤ ζ

end PolyCounterexample
