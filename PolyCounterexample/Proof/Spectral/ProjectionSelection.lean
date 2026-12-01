module

public import PolyCounterexample.Proof.Spectral.ProjectionImprovement
public import ThomGame.Analysis.MatrixALTSelectionFamily
public import ThomGame.Analysis.MatrixALTTerminalCoverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

/-- Actual minimum-rank selection data; existence is proved below from
the paper's spectral input, including termination and the trace totals. -/
structure SelectedProjectionFamily (κ α : ℝ) where
  R : CMatrix d
  R_projection : IsStarProjection R
  R_loss : (normalizedTrace (1 - R)).re ≤ α
  n : ℕ
  steps_le : n ≤ 8 * d
  S : ℕ → CMatrix d
  P : Fin n → CMatrix d
  F : Fin n → CMatrix d
  start : S 0 = 1 - R
  base_le : ∀ i, 1 - R ≤ S i
  selected : ∀ i : Fin n,
    MatrixALTSelectionCandidate U κ R (S i) (P i) ∧
    (∀ q, MatrixALTSelectionCandidate U κ R (S i) q → (P i).rank ≤ q.rank) ∧
    MatrixProjectionImprovement U κ α (P i) (F i) ∧ S (i.val + 1) = S i + F i
  terminal : ¬∃ p, MatrixALTSelectionCandidate U κ R (S n) p
  terminal_sum : S n = (1 - R) + ∑ i, F i
  source_mass : (∑ i, matrixTraceReal d (P i)) ≤ 8
  corrected_mass : (∑ i, matrixTraceReal d (F i)) ≤ 8 / 3
  corrected_energy : (∑ i, matrixCoordinateEnergy U (F i)) ≤ 8 * α

/-- Run the minimum-rank selection process and package its terminal family. -/
theorem spectral_selected_projection_family (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    Nonempty (SelectedProjectionFamily U (FilteringParameters.kappa lam)
      (FilteringParameters.alpha m lam theta)) := by
  obtain ⟨R, hR, hRloss, _, hcorrect⟩ :=
    spectral_projection_improvement U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  have hcorrect' : ∀ p, IsStarProjection p → p ≤ R →
      matrixCoordinateEnergy U p ≤ FilteringParameters.kappa lam * (normalizedTrace p).re / 64 →
        ∃ F, MatrixProjectionImprovement U (FilteringParameters.kappa lam)
          (FilteringParameters.alpha m lam theta) p F := by
    simpa only [matrixMarkovEnergy_eq_coordinate, MatrixProjectionImprovement] using hcorrect
  obtain ⟨n, hn, S, P, F, hS0, hSbase, hstep, hterm, hsum, hPmass, hFmass, hFe⟩ :=
    exists_matrixALTSelection_family U (FilteringParameters.kappa_pos hl0)
      (FilteringParameters.kappa_lt_one hl1).le
      (FilteringParameters.alpha_pos hl0 ht0 ht1).le hR hcorrect'
  exact ⟨⟨R, hR, hRloss, n, hn, S, P, F, hS0, hSbase, hstep, hterm, hsum, hPmass, hFmass, hFe⟩⟩

namespace SelectedProjectionFamily

variable {U} {κ α : ℝ} (Q : SelectedProjectionFamily U κ α)

theorem projection (i : Fin Q.n) : IsStarProjection (Q.F i) := (Q.selected i).2.2.1.1

theorem partial_sum (i : ℕ) (hi : i ≤ Q.n) :
    Q.S i = matrixProjectionPartialSum (1 - Q.R) (matrixExtendFiniteFamily Q.F) i := by
  induction i with
  | zero => simpa only [matrixProjectionPartialSum, Finset.sum_range_zero, add_zero] using Q.start
  | succ i ih =>
    have hi' : i < Q.n := by omega
    have hstep := (Q.selected ⟨i, hi'⟩).2.2.2
    change Q.S (i + 1) = Q.S i + Q.F ⟨i, hi'⟩ at hstep
    rw [hstep, matrixProjectionPartialSum_succ, ih (by omega)]
    congr 1
    exact (matrixExtendFiniteFamily_apply Q.F ⟨i, hi'⟩).symm

theorem total_energy : matrixCoordinateEnergy U (1 - Q.R) +
    (∑ i, matrixCoordinateEnergy U (Q.F i)) ≤ 9 * α := by
  have he := matrixCoordinateEnergy_projection_le_trace U Q.R_projection.one_sub
  have ht : matrixTraceReal d (1 - Q.R) ≤ α := by
    simpa only [normalizedTrace_re, matrixTraceReal] using Q.R_loss
  linarith [Q.corrected_energy]

theorem sum_sqrt_energy : matrixCoordinateEnergy U (CFC.sqrt (Q.S Q.n)) ≤ 18 * α := by
  rw [Q.terminal_sum]
  exact (matrixCoordinateEnergy_selected_sum_sqrt_le U Q.R_projection Q.F Q.projection).trans
    (by linarith [Q.total_energy])

/-- The terminal selection covers the space up to a controlled low
spectral subspace; the bound is uniform in the matrix dimension. -/
theorem coverage (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hα : 0 ≤ α)
    (γ : ℝ) (hγ : γ ≤ κ / 1024) :
    matrixTraceReal d (matrixClosedLowSpectralCut (Q.S Q.n) γ) ≤ 2^20 / κ^2 * Real.sqrt α := by
  have hS : 0 ≤ Q.S Q.n := Q.R_projection.one_sub.nonneg.trans (Q.base_le Q.n)
  have hsκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ0
  obtain ⟨θ, hθ, he⟩ := exists_matrixALT_lowCut_energy_le U hS hκ0
  have hroot : Real.sqrt (matrixCoordinateEnergy U (CFC.sqrt (Q.S Q.n))) ≤ 5 * Real.sqrt α := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Q.sum_sqrt_energy, Real.sq_sqrt hα]
  have he' : matrixCoordinateEnergy U (matrixClosedLowSpectralCut (Q.S Q.n) θ) ≤
      240 / Real.sqrt κ * Real.sqrt α := by
    calc
      _ ≤ _ := he
      _ ≤ 48 / Real.sqrt κ * (5 * Real.sqrt α) := mul_le_mul_of_nonneg_left hroot (by positivity)
      _ = _ := by ring
  have hexp := matrixALTSelection_terminal_expansion U hS Q.R_projection (Q.base_le Q.n) hκ1 Q.terminal
    (matrixClosedLowSpectralCut_isStarProjection (Q.S Q.n) θ)
    (matrixClosedLowSpectralCut_mono (Q.S Q.n) hθ.2)
  have ht : matrixTraceReal d (matrixClosedLowSpectralCut (Q.S Q.n) θ) ≤
      256 / κ * matrixCoordinateEnergy U (matrixClosedLowSpectralCut (Q.S Q.n) θ) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ0).mpr
    linarith
  have hcoef : 256 / κ * (240 / Real.sqrt κ) ≤ 2^20 / κ^2 := by
    have hsq := Real.sq_sqrt hκ0.le
    have hlow : κ ≤ Real.sqrt κ := by nlinarith [Real.sqrt_nonneg κ]
    apply (le_div_iff₀ (sq_pos_of_pos hκ0)).mpr
    have hroot' : 61440 * κ ≤ 2^20 * Real.sqrt κ := by nlinarith
    have halg : 256 / κ * (240 / Real.sqrt κ) * κ^2 = 61440 * κ / Real.sqrt κ := by
      field_simp
      <;> ring
    rw [halg]
    exact (div_le_iff₀ hsκ).mpr hroot'
  calc
    _ ≤ matrixTraceReal d (matrixClosedLowSpectralCut (Q.S Q.n) θ) :=
      matrixTraceReal_mono d (matrixClosedLowSpectralCut_mono (Q.S Q.n) (hγ.trans hθ.1))
    _ ≤ _ := ht
    _ ≤ 256 / κ * (240 / Real.sqrt κ * Real.sqrt α) :=
      mul_le_mul_of_nonneg_left he' (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg α)

end SelectedProjectionFamily

/-- All bounds in (3.25), for the family's actual terminal sum. -/
theorem spectral_selection_bounds (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    ∃ Q : SelectedProjectionFamily U (FilteringParameters.kappa lam) (FilteringParameters.alpha m lam theta),
      matrixCoordinateEnergy U (1 - Q.R) + (∑ i, matrixCoordinateEnergy U (Q.F i)) ≤
        (FilteringParameters.gamma m lam theta)^16 ∧
      matrixTraceReal d (matrixClosedLowSpectralCut (Q.S Q.n) (FilteringParameters.gamma m lam theta)) ≤
        FilteringParameters.C0 lam * Real.sqrt (FilteringParameters.alpha m lam theta) := by
  obtain ⟨Q⟩ := spectral_selected_projection_family U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  refine ⟨Q, Q.total_energy.trans (FilteringParameters.nine_alpha_le_gamma hl0 ht0 ht1), ?_⟩
  exact Q.coverage (FilteringParameters.kappa_pos hl0) (FilteringParameters.kappa_lt_one hl1).le
    (FilteringParameters.alpha_pos hl0 ht0 ht1).le _ (FilteringParameters.gamma_le_kappa_prime hl0 hl1)

end PolyCounterexample.Spectral
