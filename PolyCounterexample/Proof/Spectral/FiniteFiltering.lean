module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral.Filtering

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The weighted sum of spectral values. -/
def energy (w s : ι → ℝ) : ℝ := ∑ i, w i * s i

/-- The part of the weighted spectral energy below a cutoff. -/
def lowEnergy (w s : ι → ℝ) (κ : ℝ) : ℝ := ∑ i, w i * (if s i ≤ κ then s i else 0)

/-- The spectral energy after applying the even polynomial filter `(1 - s)^(2*n)`. -/
def filteredEnergy (w s : ι → ℝ) (n : ℕ) : ℝ := ∑ i, w i * s i * (1 - s i) ^ (2 * n)

/-- The weighted squared displacement caused by the filter `(1 - s)^n`. -/
def displacementSq (w s : ι → ℝ) (n : ℕ) : ℝ := ∑ i, w i * (1 - (1 - s i)^n)^2

/-- The weighted squared difference between two filter powers. -/
def powerDifferenceSq (w s : ι → ℝ) (j k : ℕ) : ℝ :=
  ∑ i, w i * ((1 - s i)^j - (1 - s i)^k)^2

theorem filter_power_bounds (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    0 ≤ (1 - s)^n ∧ (1 - s)^n ≤ 1 :=
  ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

theorem one_sub_filter_bound (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    0 ≤ 1 - (1 - s)^n ∧ 1 - (1 - s)^n ≤ (n : ℝ) * s := by
  refine ⟨by have h := (filter_power_bounds s hs0 hs1 n).2; linarith, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := (filter_power_bounds s hs0 hs1 n).2
    rw [pow_succ]
    push_cast
    nlinarith

theorem cutoff_polynomial_bound (s κ lam : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hκ : 0 ≤ κ) (hκlam : 2 * κ ≤ lam) (hlam : lam ≤ 1) (m : ℕ) :
    (s^2 - lam * s) * (1 - s)^(2 * m) +
        κ * (1 - κ)^(2 * m) * (if s ≤ κ then s else 0) ≤ (1 - lam)^(2 * m) := by
  have hlam0 : 0 ≤ lam := by linarith
  have hκ1 : κ ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - s)^(2 * m) := pow_nonneg (by linarith) _
  have hh0 : 0 ≤ (1 - lam)^(2 * m) := pow_nonneg (by linarith) _
  by_cases hlow : s ≤ κ
  · rw [if_pos hlow]
    have hfactor : κ * s ≤ s * (lam - s) := by nlinarith
    have hpow : (1 - κ)^(2 * m) ≤ (1 - s)^(2 * m) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hm := mul_le_mul hfactor hpow (pow_nonneg (by linarith : 0 ≤ 1 - κ) _)
      (by nlinarith : 0 ≤ s * (lam - s))
    nlinarith
  · rw [if_neg hlow, mul_zero, add_zero]
    by_cases hmid : s ≤ lam
    · have hn : s^2 - lam * s ≤ 0 := by nlinarith
      exact (mul_nonpos_of_nonpos_of_nonneg hn hp0).trans hh0
    · have hf : s^2 - lam * s ≤ 1 := by nlinarith
      have hpow : (1 - s)^(2 * m) ≤ (1 - lam)^(2 * m) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      simpa only [one_mul] using mul_le_mul hf hpow hp0 (by norm_num : (0 : ℝ) ≤ 1)

/-- The finite spectral-sum version of (3.20), prior to dividing by
the strictly positive cutoff coefficient. -/
theorem low_energy_bound (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (κ lam δ : ℝ) (hκ : 0 ≤ κ) (hκlam : 2 * κ ≤ lam) (hlam : lam ≤ 1) (m : ℕ)
    (hpoly : -δ ≤ ∑ i, w i * ((s i)^2 - lam * s i) * (1 - s i)^(2 * m)) :
    κ * (1 - κ)^(2 * m) * lowEnergy w s κ ≤ δ + (1 - lam)^(2 * m) := by
  have hi (i : ι) := mul_le_mul_of_nonneg_left
    (cutoff_polynomial_bound (s i) κ lam (hs i).1 (hs i).2 hκ hκlam hlam m) (hw i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  have hmass' := mul_le_mul_of_nonneg_right hmass (pow_nonneg (by linarith : 0 ≤ 1 - lam) (2 * m))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have he : (∑ i, w i * (κ * (1 - κ)^(2 * m) * (if s i ≤ κ then s i else 0))) =
      κ * (1 - κ)^(2 * m) * lowEnergy w s κ := by
    unfold lowEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hsum
  simp only [mul_assoc] at hpoly
  simp only [one_mul] at hmass'
  linarith

theorem low_energy_le (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (κ lam δ μ : ℝ) (hκ : 0 < κ) (hκlam : 2 * κ ≤ lam) (hlam : lam ≤ 1) (m : ℕ)
    (hpoly : -δ ≤ ∑ i, w i * ((s i)^2 - lam * s i) * (1 - s i)^(2 * m))
    (hbudget : δ + (1 - lam)^(2 * m) ≤ κ * (1 - κ)^(2 * m) * μ) :
    lowEnergy w s κ ≤ μ := by
  have h := (low_energy_bound w s hw hs hmass κ lam δ hκ.le hκlam hlam m hpoly).trans hbudget
  have hpos : 0 < κ * (1 - κ)^(2 * m) := by
    have : 0 < 1 - κ := by linarith
    positivity
  exact (mul_le_mul_iff_right₀ hpos).mp h

theorem filtered_energy_cutoff (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (n : ℕ) :
    filteredEnergy w s n ≤ lowEnergy w s κ + (1 - κ)^(2 * n) := by
  have hi (i : ι) : s i * (1 - s i)^(2 * n) ≤
      (if s i ≤ κ then s i else 0) + (1 - κ)^(2 * n) := by
    by_cases hlow : s i ≤ κ
    · rw [if_pos hlow]
      have hp := (filter_power_bounds (s i) (hs i).1 (hs i).2 (2 * n)).2
      have hm := mul_le_mul_of_nonneg_left hp (hs i).1
      have hn := pow_nonneg (by linarith : 0 ≤ 1 - κ) (2 * n)
      linarith
    · rw [if_neg hlow, zero_add]
      have hp := pow_le_pow_left₀ (by linarith [(hs i).2] : 0 ≤ 1 - s i)
        (by linarith : 1 - s i ≤ 1 - κ) (2 * n)
      simpa only [one_mul] using mul_le_mul (hs i).2 hp
        (pow_nonneg (by linarith [(hs i).2] : 0 ≤ 1 - s i) _) (by norm_num : (0 : ℝ) ≤ 1)
  have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hi i) (hw i))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← mul_assoc] at he
  have hm := mul_le_mul_of_nonneg_right hmass (pow_nonneg (by linarith : 0 ≤ 1 - κ) (2 * n))
  exact he.trans (by simpa only [one_mul, lowEnergy] using add_le_add_right hm (lowEnergy w s κ))

theorem displacement_cutoff_pointwise (s κ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hκ : 0 < κ) (n : ℕ) :
    (1 - (1 - s)^n)^2 ≤ (n : ℝ)^2 * (if s ≤ κ then s else 0) + s / κ := by
  have hp := one_sub_filter_bound s hs0 hs1 n
  have hb := filter_power_bounds s hs0 hs1 n
  by_cases hlow : s ≤ κ
  · rw [if_pos hlow]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsq : (1 - (1 - s)^n)^2 ≤ ((n : ℝ) * s)^2 := by nlinarith
    have hss : s^2 ≤ s := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hss (sq_nonneg (n : ℝ))
    have hdiv := div_nonneg hs0 hκ.le
    nlinarith
  · rw [if_neg hlow, mul_zero, zero_add]
    have hdiv : 1 ≤ s / κ := (le_div_iff₀ hκ).mpr (by linarith)
    nlinarith

theorem displacement_cutoff (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    displacementSq w s n ≤ (n : ℝ)^2 * lowEnergy w s κ + energy w s / κ := by
  have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (displacement_cutoff_pointwise (s i) κ (hs i).1 (hs i).2 hκ n) (hw i))
  unfold displacementSq lowEnergy energy
  refine he.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end PolyCounterexample.Spectral.Filtering
