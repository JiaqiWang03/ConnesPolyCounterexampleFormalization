module

public import PolyCounterexample.Spec.SignRounding
public import PolyCounterexample.Spec.Readout

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis

/-- The six symmetries used in the small-penalty proof of Theorem 5.10. -/
def CorrectedTuple : Prop :=
  ∀ (d : ℕ) [NeZero d] (A : Fin 6 → CMatrix d),
    (∀ j, Matrix.IsHermitian (A j)) → (∀ j, matrixOpNorm (A j) ≤ 1) →
    let ρ := roundingPenalty A (fun i => retainedPenalty i)
    ∃ S : Fin 6 → UnitaryMatrix d,
      (∀ j, S j*S j = 1) ∧ (S 3*S 5)^6 = 1 ∧ (S 5*S 0)^3 = 1 ∧
      (∀ j, hsNorm (A j-(S j).val) ≤ 11*Real.sqrt ρ) ∧
      (∀ i : Fin 15, unitaryLength (FreeMonoid.lift S (retainedPenalty i)) ≤ 793*Real.sqrt ρ)

end PolyCounterexample.Rounding
