module

public import PolyCounterexample.Spec.IntegerRelations
public import ThomGame.Analysis.MatrixLazyMarkov

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis ThomGame.Word

/-- The map L = I - T from Section 3.2, with the six-generator lazy average. -/
def integerMarkovDefect {d : ℕ} (U : Fin 6 → UnitaryMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  LinearMap.id - matrixLazyMarkov U

/-- Equation (3.10). The real part is the order on the real quadratic form
of the self-adjoint map L² - L/144. All fifteen input relators are fixed in
`IntegerRelations`; no certificate or spectral assertion is an input. -/
def IntegerSpectralEstimate : Prop :=
  ∀ (d : ℕ) [NeZero d] (U : Fin 6 → UnitaryMatrix d) (ε : ℝ), 0 ≤ ε →
    (∀ s, unitaryLength (eval U (IntegerRelations.relator s)) ≤ ε) →
    ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      -26 * ε ≤ (normalizedTrace (star X *
        (integerMarkovDefect U (integerMarkovDefect U X) -
          (1 / 144 : ℂ) • integerMarkovDefect U X))).re

end PolyCounterexample

namespace PolyCounterexample

open ThomGame.Analysis

/-- Kernel assertion of `prop:Ktransfer`. It does not require exact relations. -/
theorem integerMarkovDefect_eq_zero_iff {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d)
    (X : CMatrix d) : integerMarkovDefect U X = 0 ↔ ∀ j, Commute (U j).val X := by
  change X - matrixLazyMarkov U X = 0 ↔ _
  rw [sub_eq_zero, eq_comm, matrixLazyMarkov_fixed_iff]

end PolyCounterexample
