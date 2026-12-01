module

public import PolyCounterexample.Proof.Spectral.MatrixFiltering
public import PolyCounterexample.Proof.Spectral.FilteringParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis

/-- Lemma 3.4 with the exact parameter definitions and actual matrix
contractions. All numerical budgets are discharged, not assumed. -/
theorem spectral_filtering_estimate : SpectralFilteringEstimate := by
  intro d m _ _ U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin X hX
  let D := markovResolution U
  let x := finiteMatrixHilbertEquiv d X
  let w := D.weight x
  let s := D.value
  let κ := FilteringParameters.kappa lam
  let β := FilteringParameters.beta m lam theta
  let μ := FilteringParameters.mu m lam theta
  let N := FilteringParameters.N lam theta
  let L := FilteringParameters.L m lam theta
  have hκ : 0 < κ := FilteringParameters.kappa_pos hl0
  have hκ1 : κ ≤ 1 := (FilteringParameters.kappa_lt_one hl1).le
  have hβ : 0 ≤ β := (FilteringParameters.beta_pos hl0 ht0 ht1).le
  have hw : ∀ i, 0 ≤ w i := D.weight_nonneg x
  have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 :=
    D.value_range (markovHilbertDefect_nonneg U) (markovHilbertDefect_le_one U)
  have hmass : (∑ i, w i) ≤ 1 := markovResolution_mass U X hX
  have hlow : Filtering.lowEnergy w s κ ≤ μ :=
    matrix_filtering_low_energy U κ lam (C * ε) μ hκ
      (by dsimp [κ, FilteringParameters.kappa]; linarith) hl1.le
      (FilteringParameters.mcut m lam theta) hin
      (FilteringParameters.filtering_budget hl0 hl1 ht0 ht1 hC hε0 hε) X hX
  have hbudget : (L : ℝ)^2 * Filtering.lowEnergy w s κ ≤ β^2 / 4 := by
    have he := mul_le_mul_of_nonneg_left hlow (sq_nonneg (L : ℝ))
    exact he.trans_eq (FilteringParameters.mu_budget hl0 ht0 ht1)
  have hNL : N ≤ L := FilteringParameters.L_ge_N
  have hNdecay : (1 - κ)^N ≤ theta / 16 := FilteringParameters.N_decay_kappa hl0 hl1 ht0
  change hsNorm (X - (matrixLazyMarkov U ^ L) X) ≤ Real.sqrt (matrixMarkovEnergy U X / κ) + β / 2 ∧
    matrixMarkovEnergy U ((matrixLazyMarkov U ^ L) X) ≤ μ + (1 - κ)^(2 * L) ∧
    μ + (1 - κ)^(2 * L) ≤ β^2 / 2 ∧
    hsNorm ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov U ^ L) X) ≤ β / 2 + theta / 16 ∧
    hsNorm ((matrixLazyMarkov U ^ (2 * N)) X - (matrixLazyMarkov U ^ N) X) ≤ β / 2 + theta / 16
  refine ⟨?_, ?_, FilteringParameters.filtered_energy_budget hl0 hl1 ht0 ht1, ?_, ?_⟩
  · rw [markovResolution_displacement, markovResolution_energy]
    exact Filtering.displacement_sqrt_bound w s hw hs κ β hκ hβ L hbudget
  · rw [markovResolution_filtered_energy]
    exact (Filtering.filtered_energy_cutoff w s hw hs hmass κ hκ.le hκ1 L).trans
      (add_le_add hlow le_rfl)
  · rw [markovResolution_power_difference]
    exact Filtering.power_difference_sqrt_bound w s hw hs hmass κ β (theta / 16)
      hκ.le hκ1 hβ (by positivity) N L L hNL (Nat.sub_le _ _) hbudget hNdecay
  · rw [hsNorm_sub_comm, markovResolution_power_difference]
    exact Filtering.power_difference_sqrt_bound w s hw hs hmass κ β (theta / 16)
      hκ.le hκ1 hβ (by positivity) N (2 * N) L (by omega) (by omega) hbudget hNdecay

end PolyCounterexample.Spectral
