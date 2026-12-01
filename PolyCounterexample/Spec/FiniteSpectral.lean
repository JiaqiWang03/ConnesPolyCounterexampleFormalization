module

public import PolyCounterexample.Spec.FiniteRelations
public import ThomGame.Analysis.MatrixLazyMarkov

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis ThomGame.Word

/-- Evaluation of the literal 375-entry list (3.5), including repetitions. -/
def finiteSpectralTuple {d : ℕ} (U : FiniteRelations.Generator → UnitaryMatrix d) :
    Fin FiniteRelations.averagingWords.length → UnitaryMatrix d :=
  fun i => eval U (FiniteRelations.averagingWords.get i)

/-- The Markov defect associated with the literal finite spectral tuple. -/
def finiteMarkovDefect {d : ℕ} (U : FiniteRelations.Generator → UnitaryMatrix d) :
    CMatrix d →ₗ[ℂ] CMatrix d := LinearMap.id - matrixLazyMarkov (finiteSpectralTuple U)

/-- Proposition 3.2, equation (3.6), with all 47 input equations and the
specified ordered list. The norm restriction is the matrix operator norm. -/
def FiniteSpectralEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (U : FiniteRelations.Generator → UnitaryMatrix d) (ε : ℝ),
    0 ≤ ε → FiniteRelations.Defects U ε →
    ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      -((2 : ℝ)^80 * ε) ≤ (normalizedTrace (star X *
        (finiteMarkovDefect U (finiteMarkovDefect U X) -
          (1 / 96 : ℂ) • finiteMarkovDefect U X))).re

end PolyCounterexample
