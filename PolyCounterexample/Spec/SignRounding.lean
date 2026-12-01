module

public import ThomGame.Analysis.MatrixSpectralCut

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis

/-- The zero eigenspace is assigned +1, as in Lemma 5.8. -/
def scalarSign (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Apply the scalar sign function to a Hermitian matrix by functional calculus. -/
def matrixSign {d : ℕ} (A : CMatrix d) : CMatrix d := cfc scalarSign A

/-- Evaluate a list of generator indices as a product of matrices. -/
def evalWord {N d : ℕ} (A : Fin N → CMatrix d) (w : List (Fin N)) : CMatrix d :=
  (w.map A).prod

/-- The normalized trace penalty for failure of one word to evaluate to one. -/
def wordPenalty {d : ℕ} (B : CMatrix d) : ℝ :=
  2 - 2*(ThomGame.Analysis.normalizedTrace B).re

/-- The sum of trace penalties over the selected words. -/
def roundingPenalty {N m d : ℕ} (A : Fin N → CMatrix d) (w : Fin m → List (Fin N)) : ℝ :=
  ∑ k, wordPenalty (evalWord A (w k))

/-- Matrix specialization of Lemma 5.8, with its original quantitative bounds. -/
def MatrixSignRounding : Prop :=
  ∀ (d N m : ℕ) [NeZero d] (A : Fin N → CMatrix d) (w : Fin m → List (Fin N)),
    (∀ j, Matrix.IsHermitian (A j)) → (∀ j, matrixOpNorm (A j) ≤ 1) →
    (∀ j, ∃ k, j ∈ w k) →
    let ρ := roundingPenalty A w
    0 ≤ ρ ∧
    (∀ j, star (matrixSign (A j)) = matrixSign (A j) ∧ matrixSign (A j)*matrixSign (A j) = 1) ∧
    (∀ j, hsNorm (A j-matrixSign (A j)) ≤ Real.sqrt (ρ/2)) ∧
    (∀ k, hsNorm (1-evalWord A (w k)) ≤ Real.sqrt ρ) ∧
    (∀ (L : ℕ), (∀ k, (w k).length ≤ L) → ∀ k,
      hsNorm (1-evalWord (fun j => matrixSign (A j)) (w k)) ≤
        (1+(L:ℝ)/Real.sqrt 2)*Real.sqrt ρ)

end PolyCounterexample.Rounding
