module

public import PolyCounterexample.Proof.Normalization.MarkovCuts
public import ThomGame.Analysis.SpectralRestrictedCoarea
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
open MeasureTheory Set ThomGame.Analysis
open FiniteProbability
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem real_energy_eq (f : Fin n → ℝ) :
    P.energy (fun i => (f i : ℂ)) =
      ∑ z : Fin n × Fin n, (P.edgeWeight z.1 z.2 / 2) * (f z.2 - f z.1)^2 := by
  rw [Fintype.sum_prod_type]
  unfold energy
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem boundary_upperSet_eq (f : Fin n → ℝ) (t : ℝ) :
    P.boundary (upperSet f t) = ∑ z : Fin n × Fin n, (P.edgeWeight z.1 z.2 / 2) *
      (spectralStep t (f z.2) - spectralStep t (f z.1))^2 := by
  rw [← P.energy_indicator]
  have he : μ.indicator (upperSet f t) = fun i => (spectralStep t (f i) : ℂ) := by
    funext i
    simp [FiniteProbability.indicator, upperSet, spectralStep, apply_ite]
  rw [he, P.real_energy_eq]

theorem boundary_upperSet_integrable (f : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => P.boundary (upperSet f t)) volume a b := by
  simp_rw [P.boundary_upperSet_eq]
  exact weighted_spectralStep_intervalIntegrable a b _ _ _

theorem active_edge_mass_le (f : Fin n → ℝ) (a : ℝ) :
    (∑ z : Fin n × Fin n,
      spectralActiveWeight a (P.edgeWeight z.1 z.2 / 2) (f z.1) (f z.2)) ≤
      μ.setMass (upperSet f a) := by
  calc
    _ ≤ ∑ z : Fin n × Fin n, (P.edgeWeight z.1 z.2 / 2) *
        (spectralStep a (f z.1) + spectralStep a (f z.2)) :=
      Finset.sum_le_sum (fun z _ => spectralActiveWeight_le_steps a _ _ _
        (div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num)))
    _ = μ.setMass (upperSet f a) := by
      rw [Fintype.sum_prod_type]
      simp only [mul_add, Finset.sum_add_distrib]
      have hl : (∑ i, ∑ j, P.edgeWeight i j / 2 * spectralStep a (f i)) =
          (∑ i, μ.mass i * spectralStep a (f i)) / 2 := by
        simp only [← Finset.sum_mul, ← Finset.sum_div, P.edgeWeight_row]
        simp only [div_mul_eq_mul_div, Finset.sum_div]
      have hr : (∑ i, ∑ j, P.edgeWeight i j / 2 * spectralStep a (f j)) =
          (∑ i, μ.mass i * spectralStep a (f i)) / 2 := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, ← Finset.sum_div, P.edgeWeight_col]
        simp only [div_mul_eq_mul_div, Finset.sum_div]
      rw [hl, hr]
      have hm : (∑ i, μ.mass i * spectralStep a (f i)) = μ.setMass (upperSet f a) := by
        simp [setMass, upperSet, spectralStep, mul_ite, Finset.sum_filter]
      rw [hm]
      ring

theorem boundary_smoothed_coarea (S : Finset (Fin n)) :
    (∫ t in (1:ℝ)/3..(2:ℝ)/3, P.boundary (upperSet (P.smoothedIndicator S) t)) ≤
      Real.sqrt (3 * μ.setMass S * P.energy (P.action (μ.indicator S))) := by
  have hmass : (∑ z : Fin n × Fin n,
      spectralActiveWeight ((1:ℝ)/3) (P.edgeWeight z.1 z.2 / 2)
        (P.smoothedIndicator S z.1) (P.smoothedIndicator S z.2)) ≤ 3 * μ.setMass S := by
    calc
      _ ≤ μ.setMass (upperSet (P.smoothedIndicator S) ((1:ℝ)/3)) := P.active_edge_mass_le _ _
      _ ≤ (∑ i, μ.mass i * P.smoothedIndicator S i) / ((1:ℝ)/3) :=
        μ.upperSet_mass_le (P.smoothedIndicator_nonneg S) (by norm_num)
      _ = _ := by rw [P.smoothedIndicator_integral]; ring
  have hc := weighted_spectralStep_coarea_of_mass_le ((1:ℝ)/3) ((2:ℝ)/3) (by norm_num)
    (fun z : Fin n × Fin n => P.edgeWeight z.1 z.2 / 2)
    (fun z => P.smoothedIndicator S z.1) (fun z => P.smoothedIndicator S z.2)
    (fun z => div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num)) (3 * μ.setMass S) hmass
  simp_rw [← P.boundary_upperSet_eq] at hc
  rw [← P.real_energy_eq] at hc
  have he : (fun i => (P.smoothedIndicator S i : ℂ)) = P.action (μ.indicator S) := by
    ext i
    exact (P.action_indicator S i).symm
  rwa [he] at hc

/-- Extract a cut close to `S` whose boundary is controlled by the smoothed-indicator defect. -/
theorem exists_smoothed_cut (hP : P.positive) (S : Finset (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (hS : μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) ≤
      r * Real.sqrt (μ.setMass S)) :
    ∃ U : Finset (Fin n), μ.setMass (symmDiff U S) ≤ 9 * P.boundary S ∧
      P.boundary U ≤ 6 * Real.sqrt r * μ.setMass S := by
  obtain ⟨t, ht, hbound⟩ := exists_le_intervalIntegral_average (by norm_num : (1:ℝ)/3 < 2/3)
    (P.boundary_upperSet_integrable (P.smoothedIndicator S) ((1:ℝ)/3) ((2:ℝ)/3))
  refine ⟨upperSet (P.smoothedIndicator S) t, ?_, ?_⟩
  · have h := μ.upperSet_symmDiff_mass_le S (P.smoothedIndicator S) ht.1 ht.2
    have he : (fun i => (P.smoothedIndicator S i : ℂ)) = P.action (μ.indicator S) := by
      ext i
      exact (P.action_indicator S i).symm
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (P.smoothedIndicator_distance_sq hP S) (by norm_num))
  · have hco := P.boundary_smoothed_coarea S
    have henergy := P.smoothedIndicator_energy_le S hr hS
    have hsqrt : Real.sqrt (3 * μ.setMass S * P.energy (P.action (μ.indicator S))) ≤
        2 * Real.sqrt r * μ.setMass S := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg r)) (μ.setMass_nonneg S), ?_⟩
      have hmul := mul_le_mul_of_nonneg_left henergy
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (μ.setMass_nonneg S))
      have hsq := Real.sq_sqrt hr
      nlinarith [mul_nonneg hr (sq_nonneg (μ.setMass S))]
    norm_num at hbound
    nlinarith

end PolyCounterexample.FiniteReversibleMarkov
