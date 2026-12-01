module

public import PolyCounterexample.Proof.Normalization.MarkovPartitionConstruction
public import ThomGame.Analysis.PositiveSpectralStep
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
open MeasureTheory ThomGame.Analysis
open FiniteProbability
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- The edge-weighted total variation of a real function. -/
def variation (f : Fin n → ℝ) : ℝ :=
  ∑ z : Fin n × Fin n, (P.edgeWeight z.1 z.2 / 2) * |f z.2 - f z.1|

theorem positive_level_integrable (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Integrable (fun t => P.energy (fun i => (positiveSpectralStep t (f i) : ℂ))) := by
  simp_rw [P.real_energy_eq]
  exact integrable_finsetSum Finset.univ (fun z _ =>
    (positiveSpectralStep_sub_sq_integrable (hf z.1) (hf z.2)).const_mul _)

theorem positive_level_integral (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∫ t, P.energy (fun i => (positiveSpectralStep t (f i) : ℂ))) = P.variation f := by
  simp_rw [P.real_energy_eq]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, positiveSpectralStep_sub_sq_integral (hf _) (hf _), variation]
  · intro z _
    exact (positiveSpectralStep_sub_sq_integrable (hf z.1) (hf z.2)).const_mul _

theorem l1_bound_of_half_support (C : Finset (Fin n)) (hC : P.halfSetExpansion C)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hsupp : ∀ i, 0 < f i → i ∈ C)
    (hhalf : μ.setMass (upperSet f 0 |>.filter (fun i => 0 < f i)) ≤ μ.setMass C / 2) :
    (∑ i, μ.mass i * f i) ≤ 36 * P.variation f := by
  classical
  have hlevels (t : ℝ) :
      (∑ i, μ.mass i * positiveSpectralStep t (f i)) ≤
        36 * P.energy (fun i => (positiveSpectralStep t (f i) : ℂ)) := by
    by_cases ht : 0 < t
    · simp only [positiveSpectralStep_of_pos ht]
      have hsub : upperSet f t ⊆ C := by
        intro i hi
        exact hsupp i (ht.trans_le (Finset.mem_filter.mp hi).2)
      have hmass : μ.setMass (upperSet f t) ≤ μ.setMass C / 2 := by
        apply (μ.setMass_mono ?_).trans hhalf
        intro i hi
        have hfi := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.le.trans hfi⟩, ht.trans_le hfi⟩
      have hc := hC (upperSet f t) hsub hmass
      have he : (fun i => (spectralStep t (f i) : ℂ)) = μ.indicator (upperSet f t) := by
        ext i
        simp [spectralStep, FiniteProbability.indicator, upperSet, apply_ite]
      rw [he, P.energy_indicator]
      have hm : (∑ i, μ.mass i * spectralStep t (f i)) = μ.setMass (upperSet f t) := by
        simp [spectralStep, setMass, upperSet, mul_ite, Finset.sum_filter]
      rw [hm]
      linarith
    · simp only [positiveSpectralStep_of_nonpos (le_of_not_gt ht) (hf _), Complex.ofReal_zero,
        mul_zero, Finset.sum_const_zero]
      simp [energy]
  have hI : Integrable (fun t => ∑ i, μ.mass i * positiveSpectralStep t (f i)) :=
    integrable_finsetSum Finset.univ (fun i _ => (positiveSpectralStep_integrable (f i)).const_mul _)
  have hb := integral_mono hI ((P.positive_level_integrable f hf).const_mul 36) hlevels
  rw [integral_finsetSum, integral_const_mul, P.positive_level_integral f hf] at hb
  · simpa only [integral_const_mul, positiveSpectralStep_integral (hf _)] using hb
  · intro i _
    exact (positiveSpectralStep_integrable (f i)).const_mul _

/-- Weighted Cauchy--Schwarz controls total variation by the Dirichlet energy. -/
theorem variation_le_energy (f : Fin n → ℝ) :
    P.variation f ≤ Real.sqrt (P.energy (fun i => (f i : ℂ)) / 2) := by
  have hw : ∀ z : Fin n × Fin n, 0 ≤ P.edgeWeight z.1 z.2 / 2 :=
    fun z => div_nonneg (P.edgeWeight_nonneg _ _) (by norm_num)
  have hsq := weighted_abs_sum_sq_le (fun z : Fin n × Fin n => P.edgeWeight z.1 z.2 / 2)
    (fun z => f z.2 - f z.1) hw
  have hmass : (∑ z : Fin n × Fin n, P.edgeWeight z.1 z.2 / 2) = (1:ℝ)/2 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_div, P.edgeWeight_row, μ.total]
  rw [hmass, ← P.real_energy_eq] at hsq
  exact Real.le_sqrt_of_sq_le (by simpa only [variation, div_eq_mul_inv, one_mul, mul_comm] using hsq)

end PolyCounterexample.FiniteReversibleMarkov
