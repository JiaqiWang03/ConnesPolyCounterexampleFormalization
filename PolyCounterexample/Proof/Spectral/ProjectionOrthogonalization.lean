module

public import PolyCounterexample.Proof.Spectral.ProjectionSelection
public import PolyCounterexample.Proof.Spectral.ResolventRounding
public import PolyCounterexample.Proof.Spectral.OrthogonalizationParameters
public import ThomGame.Analysis.MatrixALTOrthogonalFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d m : ℕ} [NeZero d] [NeZero m] {U : Fin m → UnitaryMatrix d} {κ α : ℝ}

/-- Rounded projections dominated by a selected family, with energy, mass,
weighted-trace, and coverage bounds. -/
structure RoundedProjectionFamily (Q : SelectedProjectionFamily U κ α) (γ : ℝ) where
  q : Fin Q.n → CMatrix d
  projection : ∀ i, IsStarProjection (q i)
  rank_le : ∀ i, (q i).rank ≤ (Q.F i).rank
  energy : (∑ i, matrixCoordinateEnergy U (q i)) ≤ 37 * γ^2
  mass : (∑ i, matrixTraceReal d (q i)) ≤ 8 / 3
  weighted : (∑ i : Fin Q.n, (normalizedTrace ((Q.S i)^2 * q i)).re) ≤ 3 * γ
  coverage : matrixFamilyCoverageDefect q ≤ α + 2^20 / κ^2 * Real.sqrt α + 7 * γ

/-- Round the selected projections through the resolvent construction while
preserving the required trace and energy controls. -/
theorem exists_rounded_projection_family (Q : SelectedProjectionFamily U κ α)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hα : 0 ≤ α) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hγκ : γ ≤ κ / 1024) (hαγ : 9 * α ≤ γ^16) :
    Nonempty (RoundedProjectionFamily Q γ) := by
  have ht : (∑ i ∈ Finset.range Q.n, (normalizedTrace (matrixExtendFiniteFamily Q.F i)).re) ≤ 3 := by
    rw [matrixExtendFiniteFamily_sum Q.F (fun X => (normalizedTrace X).re)]
    have he : (∑ i, (normalizedTrace (Q.F i)).re) ≤ 8 / 3 := by
      simpa only [normalizedTrace_re, matrixTraceReal] using Q.corrected_mass
    linarith
  have hE : matrixCoordinateEnergy U (1 - Q.R) +
      (∑ i ∈ Finset.range Q.n, matrixCoordinateEnergy U (matrixExtendFiniteFamily Q.F i)) ≤ γ^16 := by
    rw [matrixExtendFiniteFamily_sum]
    exact Q.total_energy.trans hαγ
  obtain ⟨q, hp, he, hw, hc⟩ := exists_resolvent_projection_family hγ0 hγ4 Q.R_projection
    (matrixExtendFiniteFamily Q.F) (matrixExtendFiniteFamily_projection Q.F Q.projection) U Q.n ht hE
  simp only [matrixExtendFiniteFamily_apply] at hp
  have hm : (∑ i, matrixTraceReal d (q i)) ≤ 8 / 3 := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans Q.corrected_mass
    have hi := matrixProjection_rank_trace_mono (hp i).1 (Q.projection i) (hp i).2
    simpa only [normalizedTrace_re, matrixTraceReal] using hi
  have hsum : matrixProjectionPartialSum (1 - Q.R) (matrixExtendFiniteFamily Q.F) Q.n = Q.S Q.n :=
    (Q.partial_sum Q.n le_rfl).symm
  rw [hsum] at hc
  have hcov := Q.coverage hκ0 hκ1 hα γ hγκ
  have hcov' : (normalizedTrace (matrixClosedLowSpectralCut (Q.S Q.n) γ)).re ≤
      2^20 / κ^2 * Real.sqrt α := by
    simpa only [normalizedTrace_re, matrixTraceReal] using hcov
  refine ⟨⟨q, fun i => (hp i).1, fun i => (hp i).2, he, hm, ?_, ?_⟩⟩
  · have hid (i : Fin Q.n) := Q.partial_sum i i.isLt.le
    simpa only [← hid] using hw
  · exact hc.trans (add_le_add (add_le_add Q.R_loss hcov') le_rfl)

/-- Orthogonal partial isometries, with exactly the paper's total
energy budget b_I and complement trace budget. -/
theorem spectral_projection_orthogonalization (U : Fin m → UnitaryMatrix d) (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    ∃ Q : SelectedProjectionFamily U (FilteringParameters.kappa lam) (FilteringParameters.alpha m lam theta),
    ∃ B : RoundedProjectionFamily Q (FilteringParameters.gamma m lam theta),
    ∃ V : Fin Q.n → CMatrix d,
      (∀ i, IsStarProjection ((V i)ᴴ * V i)) ∧
      (∀ i, IsStarProjection (V i * (V i)ᴴ)) ∧
      (∀ i, V i * (V i)ᴴ ≤ B.q i) ∧
      Pairwise (fun i j => ((V i)ᴴ * V i) * ((V j)ᴴ * V j) = 0) ∧
      (∑ i, matrixCoordinateEnergy U (V i)) ≤ FilteringParameters.b m lam theta ∧
      (∑ i, matrixCoordinateEnergy U ((V i)ᴴ * V i)) ≤ 4 * ∑ i, matrixCoordinateEnergy U (V i) ∧
      IsStarProjection (1 - ∑ i, (V i)ᴴ * V i) ∧
      matrixTraceReal d (1 - ∑ i, (V i)ᴴ * V i) ≤
        FilteringParameters.alpha m lam theta +
        FilteringParameters.C0 lam * Real.sqrt (FilteringParameters.alpha m lam theta) +
        7 * FilteringParameters.gamma m lam theta + 4 * FilteringParameters.a m lam theta := by
  obtain ⟨Q⟩ := spectral_selected_projection_family U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  obtain ⟨B⟩ := exists_rounded_projection_family Q (FilteringParameters.kappa_pos hl0)
    (FilteringParameters.kappa_lt_one hl1).le (FilteringParameters.alpha_pos hl0 ht0 ht1).le
    (FilteringParameters.gamma_pos hl0 ht0 ht1) FilteringParameters.gamma_le_quarter
    (FilteringParameters.gamma_le_kappa_prime hl0 hl1)
    (FilteringParameters.nine_alpha_le_gamma hl0 ht0 ht1)
  obtain ⟨V, hVi, hVf, hVq, horth, hVe, hPe, hcov⟩ := exists_matrixOrthogonalFamily_ALT_3_14
    (a := FilteringParameters.a m lam theta) (t := (FilteringParameters.t m lam theta : ℝ))
    B.projection U (B.mass.trans (by norm_num)) B.energy
    (FilteringParameters.a_pos hl0 ht0 ht1)
    (by exact_mod_cast FilteringParameters.t_pos (m := m) hl0 ht0 ht1)
  refine ⟨Q, B, V, hVi, hVf, hVq, horth,
    hVe.trans (FilteringParameters.orthogonalization_budget hl0 ht0 ht1), hPe,
    (matrixOrthogonalSum_projection _ hVi horth).one_sub, ?_⟩
  rw [matrixFamilyCoverageDefect_orthogonal _ hVi horth] at hcov
  have ht : matrixTraceReal d (1 - ∑ i, (V i)ᴴ * V i) =
      (normalizedTrace (1 - ∑ i, (V i)ᴴ * V i)).re := (normalizedTrace_re _).symm
  rw [ht]
  have hc := B.coverage
  change matrixFamilyCoverageDefect B.q ≤
    FilteringParameters.alpha m lam theta +
    FilteringParameters.C0 lam * Real.sqrt (FilteringParameters.alpha m lam theta) +
    7 * FilteringParameters.gamma m lam theta at hc
  linarith

end PolyCounterexample.Spectral
