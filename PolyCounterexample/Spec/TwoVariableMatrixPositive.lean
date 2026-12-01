module

public import PolyCounterexample.Spec.TwoVariableEvaluation
public import ThomGame.Analysis.MatrixOperatorBounds

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis

/-- The matrix-contraction assertion of Theorem B.1, for exactly the
polynomial and symbolic coefficient in (B.8). -/
def TwoVariableMatrixPositive : Prop := ∀ (d : ℕ) [NeZero d] (A B : CMatrix d),
  star A = A → star B = B → matrixOpNorm A ≤ 1 → matrixOpNorm B ≤ 1 →
    (243/4:ℝ) ≤ (ThomGame.Analysis.normalizedTrace (evalPair A B psi)).re

end PolyCounterexample.TwoVariable
