module

public import PolyCounterexample.Proof.Spectral.FiniteFiltering
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral.Filtering

open scoped BigOperators

theorem filter_difference_bounds (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (j k n : ℕ) (hjk : j ≤ k) (hkn : k - j ≤ n) :
    0 ≤ (1 - s)^j - (1 - s)^k ∧
      (1 - s)^j - (1 - s)^k ≤ (n : ℝ) * s ∧
      (1 - s)^j - (1 - s)^k ≤ (1 - s)^j := by
  have hanti := pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - s)
    (by linarith : 1 - s ≤ 1) hjk
  have hnon := (filter_power_bounds s hs0 hs1 k).1
  refine ⟨by linarith, ?_, by linarith⟩
  have he : (1 - s)^j - (1 - s)^k = (1 - s)^j * (1 - (1 - s)^(k - j)) := by
    have hk : k = j + (k - j) := by omega
    nth_rw 1 [hk]
    rw [pow_add]
    ring
  rw [he]
  have hpow := filter_power_bounds s hs0 hs1 j
  have hb := one_sub_filter_bound s hs0 hs1 (k - j)
  calc
    _ ≤ 1 * ((k - j : ℕ) * s) :=
      mul_le_mul hpow.2 hb.2 hb.1 (by norm_num)
    _ ≤ _ := by
      have hkn' : ((k - j : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hkn' hs0

theorem power_difference_cutoff_pointwise (s κ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (j k n : ℕ) (hjk : j ≤ k) (hkn : k - j ≤ n) :
    ((1 - s)^j - (1 - s)^k)^2 ≤
      (n : ℝ)^2 * (if s ≤ κ then s else 0) + (1 - κ)^(2 * j) := by
  have hb := filter_difference_bounds s hs0 hs1 j k n hjk hkn
  by_cases hlow : s ≤ κ
  · rw [ite_eq_left hlow]
    have hsq : ((1 - s)^j - (1 - s)^k)^2 ≤ ((n : ℝ) * s)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hss : s^2 ≤ s := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hss (sq_nonneg (n : ℝ))
    have hp := pow_nonneg (by linarith : 0 ≤ 1 - κ) (2 * j)
    nlinarith
  · rw [ite_eq_right hlow, mul_zero, zero_add]
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - s)
      (by linarith : 1 - s ≤ 1 - κ) j
    have hsquare : ((1 - s)^j - (1 - s)^k)^2 ≤ ((1 - κ)^j)^2 := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ 1 - κ) j]
    simpa only [← pow_mul, Nat.mul_comm j 2] using hsquare

variable {ι : Type*} [Fintype ι]

theorem power_difference_cutoff (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (j k n : ℕ) (hjk : j ≤ k) (hkn : k - j ≤ n) :
    powerDifferenceSq w s j k ≤ (n : ℝ)^2 * lowEnergy w s κ + (1 - κ)^(2 * j) := by
  have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left
      (power_difference_cutoff_pointwise (s i) κ (hs i).1 (hs i).2 hκ0 hκ1 j k n hjk hkn) (hw i))
  have hsum : (∑ i, w i * ((n : ℝ)^2 * (if s i ≤ κ then s i else 0) + (1 - κ)^(2 * j))) =
      (n : ℝ)^2 * lowEnergy w s κ + (∑ i, w i) * (1 - κ)^(2 * j) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, lowEnergy, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum] at he
  have hm := mul_le_mul_of_nonneg_right hmass (pow_nonneg (by linarith : 0 ≤ 1 - κ) (2 * j))
  exact he.trans (by simpa only [one_mul] using add_le_add_right hm ((n : ℝ)^2 * lowEnergy w s κ))

theorem displacement_sqrt_bound (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (κ β : ℝ) (hκ : 0 < κ) (hβ : 0 ≤ β)
    (n : ℕ) (hbudget : (n : ℝ)^2 * lowEnergy w s κ ≤ β^2 / 4) :
    Real.sqrt (displacementSq w s n) ≤ Real.sqrt (energy w s / κ) + β / 2 := by
  have hd := displacement_cutoff w s hw hs κ hκ n
  have he : 0 ≤ energy w s / κ := div_nonneg
    (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hs i).1)) hκ.le
  have hD : 0 ≤ displacementSq w s n := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have h₁ := Real.sq_sqrt hD
  have h₂ := Real.sq_sqrt he
  have hp := Real.sqrt_nonneg (energy w s / κ)
  have hq := Real.sqrt_nonneg (displacementSq w s n)
  nlinarith

/-- Convert the cutoff bound for two filter powers into a square-root estimate. -/
theorem power_difference_sqrt_bound (w s : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hmass : (∑ i, w i) ≤ 1)
    (κ β θ : ℝ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hβ : 0 ≤ β) (hθ : 0 ≤ θ)
    (j k n : ℕ) (hjk : j ≤ k) (hkn : k - j ≤ n)
    (hbudget : (n : ℝ)^2 * lowEnergy w s κ ≤ β^2 / 4)
    (hdecay : (1 - κ)^j ≤ θ) :
    Real.sqrt (powerDifferenceSq w s j k) ≤ β / 2 + θ := by
  have hd := power_difference_cutoff w s hw hs hmass κ hκ0 hκ1 j k n hjk hkn
  have hp : (1 - κ)^(2 * j) ≤ θ^2 := by
    have hn := pow_nonneg (by linarith : 0 ≤ 1 - κ) j
    have ht : ((1 - κ)^j)^2 ≤ θ^2 := by nlinarith
    simpa only [← pow_mul, Nat.mul_comm j 2] using ht
  have hD : 0 ≤ powerDifferenceSq w s j k :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hsq := Real.sq_sqrt hD
  have hsqrt := Real.sqrt_nonneg (powerDifferenceSq w s j k)
  nlinarith

end PolyCounterexample.Spectral.Filtering
