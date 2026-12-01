module

public import PolyCounterexample.Proof.Normalization.PositiveMarkov
public import PolyCounterexample.Proof.Normalization.ExceptionalSet
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators ComplexConjugate
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Smooth the indicator of a set by one step of the Markov kernel. -/
def smoothedIndicator (S : Finset (Fin n)) (i : Fin n) : ℝ := ∑ j ∈ S, P.kernel i j

theorem action_indicator (S : Finset (Fin n)) (i : Fin n) :
    P.action (μ.indicator S) i = (P.smoothedIndicator S i : ℂ) := by
  classical
  simp [action_apply, FiniteProbability.indicator, smoothedIndicator, mul_ite]

theorem smoothedIndicator_nonneg (S : Finset (Fin n)) (i : Fin n) : 0 ≤ P.smoothedIndicator S i :=
  Finset.sum_nonneg (fun j _ => P.nonneg i j)

theorem smoothedIndicator_le_one (S : Finset (Fin n)) (i : Fin n) : P.smoothedIndicator S i ≤ 1 := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => P.nonneg i j)).trans_eq (P.row_sum i)

theorem smoothedIndicator_integral (S : Finset (Fin n)) :
    ∑ i, μ.mass i * P.smoothedIndicator S i = μ.setMass S := by
  unfold smoothedIndicator FiniteProbability.setMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [P.stationary]

theorem pairing_indicator_action (S : Finset (Fin n)) :
    (μ.pairing (μ.indicator S) (P.action (μ.indicator S))).re =
      ∑ i ∈ S, ∑ j ∈ S, P.edgeWeight i j := by
  classical
  unfold FiniteProbability.pairing
  simp only [P.action_indicator, FiniteProbability.indicator, apply_ite, map_one, map_zero,
    mul_one, mul_zero, ite_mul, zero_mul, Complex.re_sum]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [smoothedIndicator, Finset.mul_sum, edgeWeight]

theorem energy_indicator (S : Finset (Fin n)) : P.energy (μ.indicator S) = P.boundary S := by
  classical
  rw [P.energy_identity, μ.indicator_normSq, P.pairing_indicator_action]
  have hrow (i : Fin n) : μ.mass i = (∑ j ∈ S, P.edgeWeight i j) + ∑ j ∈ Sᶜ, P.edgeWeight i j := by
    rw [Finset.sum_add_sum_compl, P.edgeWeight_row]
  unfold FiniteProbability.setMass boundary
  simp_rw [hrow]
  rw [Finset.sum_add_distrib]
  ring

theorem smoothedIndicator_distance_sq (hP : P.positive) (S : Finset (Fin n)) :
    μ.normSq (μ.indicator S - P.action (μ.indicator S)) ≤ P.boundary S := by
  simpa only [P.energy_indicator] using P.action_sub_normSq_le_energy hP (μ.indicator S)

theorem smoothedIndicator_energy_le (S : Finset (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (hS : μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) ≤
      r * Real.sqrt (μ.setMass S)) :
    P.energy (P.action (μ.indicator S)) ≤ r * μ.setMass S := by
  calc
    _ ≤ μ.norm (μ.indicator S) * μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) :=
      P.energy_action_le_defect _
    _ ≤ Real.sqrt (μ.setMass S) * (r * Real.sqrt (μ.setMass S)) := by
      rw [μ.indicator_norm]
      exact mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
    _ = r * μ.setMass S := by
      nlinarith [Real.sq_sqrt (μ.setMass_nonneg S)]

end PolyCounterexample.FiniteReversibleMarkov

namespace PolyCounterexample.FiniteProbability

open scoped BigOperators
variable {n : ℕ} (μ : FiniteProbability n)

/-- The finite level set on which `f` is at least `t`. -/
def upperSet (f : Fin n → ℝ) (t : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => t ≤ f i)

theorem upperSet_mass_le {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ} (ht : 0 < t) :
    μ.setMass (upperSet f t) ≤ (∑ i, μ.mass i * f i) / t := by
  classical
  apply (le_div_iff₀ ht).mpr
  calc
    μ.setMass (upperSet f t) * t = ∑ i ∈ upperSet f t, μ.mass i * t := Finset.sum_mul ..
    _ ≤ ∑ i ∈ upperSet f t, μ.mass i * f i := Finset.sum_le_sum (fun i hi =>
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (μ.mass_pos i).le)
    _ ≤ ∑ i, μ.mass i * f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => mul_nonneg (μ.mass_pos i).le (hf i))

theorem upperSet_symmDiff_mass_le (S : Finset (Fin n)) (f : Fin n → ℝ) {t : ℝ}
    (ht₀ : (1:ℝ)/3 ≤ t) (ht₁ : t ≤ (2:ℝ)/3) :
    μ.setMass (symmDiff (upperSet f t) S) ≤
      9 * μ.normSq (μ.indicator S - fun i => (f i : ℂ)) := by
  classical
  have hpoint (i : Fin n) (hi : i ∈ symmDiff (upperSet f t) S) :
      1 ≤ 9 * ‖μ.indicator S i - (f i : ℂ)‖^2 := by
    rcases Finset.mem_symmDiff.mp hi with ⟨hiU, hiS⟩ | ⟨hiS, hiU⟩
    · have hfi := (Finset.mem_filter.mp hiU).2
      simp only [indicator, ite_eq_right hiS, zero_sub, _root_.norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith
    · have hfi : f i < t := by simpa [upperSet] using hiU
      simp only [indicator, ite_eq_left hiS]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith
  calc
    μ.setMass (symmDiff (upperSet f t) S) ≤
        ∑ i ∈ symmDiff (upperSet f t) S, μ.mass i * (9 * ‖μ.indicator S i - (f i : ℂ)‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      nlinarith [mul_le_mul_of_nonneg_left (hpoint i hi) (μ.mass_pos i).le]
    _ ≤ ∑ i, μ.mass i * (9 * ‖μ.indicator S i - (f i : ℂ)‖^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => mul_nonneg (μ.mass_pos i).le (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by
      simp only [normSq, Pi.sub_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end PolyCounterexample.FiniteProbability
