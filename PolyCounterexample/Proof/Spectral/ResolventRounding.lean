module

public import ThomGame.Analysis.MatrixClosedLowSpectralCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The sharper range γ ≤ 1/4 is sufficient for the paper's constant
37 even with the independently proved resolvent-energy constant 9376. -/
theorem resolvent_rounding_energy_37 {γ E : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (hE : E ≤ 9376 * γ^8) : Real.sqrt (E / (2 * γ)) / γ ≤ 37 * γ^2 := by
  apply (div_le_iff₀ hγ).mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  apply (div_le_iff₀ (show 0 < 2 * γ by positivity)).mpr
  have hp : γ^8 ≤ γ^7 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hγ4 (pow_nonneg hγ.le 7)
    nlinarith [show γ^7 * γ = γ^8 by ring]
  nlinarith [pow_nonneg hγ.le 7]

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- Construct rounded projections with rank, energy, weighted-trace, and
coverage bounds from the resolvent rounding theorem. -/
theorem exists_resolvent_projection_family {γ : ℝ} {R : CMatrix d}
    (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hR : IsStarProjection R)
    (F : ℕ → CMatrix d) (hF : ∀ i, IsStarProjection (F i)) (U : Fin m → UnitaryMatrix d) (n : ℕ)
    (htrace : (∑ i ∈ Finset.range n, (normalizedTrace (F i)).re) ≤ 3)
    (henergy : matrixCoordinateEnergy U (1 - R) +
      (∑ i ∈ Finset.range n, matrixCoordinateEnergy U (F i)) ≤ γ^16) :
    ∃ q : Fin n → CMatrix d,
      (∀ i, IsStarProjection (q i) ∧ (q i).rank ≤ (F i).rank) ∧
      (∑ i, matrixCoordinateEnergy U (q i)) ≤ 37 * γ^2 ∧
      (∑ i : Fin n, (normalizedTrace (matrixProjectionPartialSum (1 - R) F i ^ 2 * q i)).re) ≤ 3 * γ ∧
      matrixFamilyCoverageDefect q ≤ (normalizedTrace (1 - R)).re +
        (normalizedTrace (matrixClosedLowSpectralCut (matrixProjectionPartialSum (1 - R) F n) γ)).re + 7 * γ := by
  obtain ⟨s, _, hp, hw, hc, he⟩ := exists_matrixResolventSpectralRounding hγ hR.one_sub F hF n htrace U
  have hD := matrixResolventDifferenceFamily_energy_gamma_le hγ (by linarith) hR.one_sub F hF U n henergy
  have hlow := matrix_spectral_complement_trace_le_closedLow
    (matrixProjectionPartialSum_nonneg hR.one_sub.nonneg F hF n) γ
  exact ⟨_, hp, he.trans (resolvent_rounding_energy_37 hγ hγ4 hD), hw,
    hc.trans (add_le_add (add_le_add le_rfl hlow) le_rfl)⟩

end PolyCounterexample.Spectral
