module

public import PolyCounterexample.Proof.Spectral.ApproximateConjugation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

theorem conjugate_dist_eq_crossing (a b q : G) :
    L.dist (a * b * a⁻¹) (q * b) = L.dist (a * b) (q * b * a) := by
  have h := L.dist_mul_right (a * b * a⁻¹) (q * b) a
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using h.symm

theorem conjugate_dist_eq_commute (a b : G) :
    L.dist (a * b * a⁻¹) b = L.dist (a * b) (b * a) := by
  simpa only [one_mul] using L.conjugate_dist_eq_crossing a b 1

theorem commute_power_right (a b : G) (n : ℕ) :
    L.dist (a * b ^ n) (b ^ n * a) ≤ (n : ℝ) * L.dist (a * b) (b * a) := by
  rw [← L.conjugate_dist_eq_commute, ← L.conjugate_dist_eq_commute]
  have he : a * b ^ n * a⁻¹ = (a * b * a⁻¹) ^ n := map_pow (MulAut.conj a) b n
  rw [he]
  exact L.dist_pow _ _ n

theorem commute_powers (a b : G) (m n : ℕ) :
    L.dist (a ^ m * b ^ n) (b ^ n * a ^ m) ≤
      (m : ℝ) * n * L.dist (a * b) (b * a) := by
  have h := L.commute_power_right (b ^ n) a m
  rw [L.dist_comm (b ^ n * a ^ m), L.dist_comm (b ^ n * a)] at h
  have hb := L.commute_power_right a b n
  exact h.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg m))

theorem product_power_error (a b : G) (n : ℕ) :
    L.dist ((a * b) ^ n) (a ^ n * b ^ n) ≤
      ((n : ℝ) * (n - 1) / 2) * L.dist (a * b) (b * a) := by
  induction n with
  | zero => simp [L.dist_self]
  | succ n ih =>
    have hcomm := L.commute_powers b a n 1
    simp only [pow_one, Nat.cast_one, mul_one] at hcomm
    rw [L.dist_comm (b * a)] at hcomm
    have he : a ^ (n + 1) * b ^ (n + 1) = a ^ n * (a * b ^ n) * b := by
      rw [pow_succ, pow_succ]
      group
    calc
      _ ≤ L.dist ((a * b) ^ (n + 1)) ((a ^ n * b ^ n) * (a * b)) +
          L.dist ((a ^ n * b ^ n) * (a * b)) (a ^ (n + 1) * b ^ (n + 1)) := L.dist_triangle _ _ _
      _ = L.dist ((a * b) ^ n) (a ^ n * b ^ n) + L.dist (b ^ n * a) (a * b ^ n) := by
        rw [pow_succ (a * b), L.dist_mul_right, he]
        have hleft : (a ^ n * b ^ n) * (a * b) = a ^ n * (b ^ n * a) * b := by group
        rw [hleft, L.dist_mul_right, L.dist_mul_left]
      _ ≤ ((n : ℝ) * (n - 1) / 2) * L.dist (a * b) (b * a) +
          (n : ℝ) * L.dist (a * b) (b * a) := add_le_add ih hcomm
      _ = _ := by push_cast; ring

/-- Iterate the crossing relation over two powers, with the stated cubic
error coefficient in the two exponents. -/
theorem crossing_powers (a b q : G) (ε : ℝ)
    (hcross : L.dist (a * b) (q * b * a) ≤ ε)
    (haq : L.dist (a * q) (q * a) ≤ ε)
    (hqb : L.dist (q * b) (b * q) ≤ ε) (m n : ℕ) :
    L.dist (a ^ m * b ^ n) (q ^ (m * n) * b ^ n * a ^ m) ≤
      ((m : ℝ) * n * (m + n) / 2) * ε := by
  have hc : L.dist (a * b * a⁻¹) (q * b) ≤ ε := by
    rw [L.conjugate_dist_eq_crossing]
    exact hcross
  have hz : L.dist (a * q * a⁻¹) q ≤ ε := by
    rw [L.conjugate_dist_eq_commute]
    exact haq
  have hp := L.conjugate_power_error a b q ε hc hz m
  have hp' := (L.dist_pow (a ^ m * b * (a ^ m)⁻¹) (q ^ m * b) n).trans
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n))
  have hqb' : L.dist (q ^ m * b) (b * q ^ m) ≤ (m : ℝ) * ε := by
    have h := L.commute_powers q b m 1
    simp only [pow_one, Nat.cast_one, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hqb (Nat.cast_nonneg m))
  have ht := (L.product_power_error (q ^ m) b n).trans
    (mul_le_mul_of_nonneg_left hqb' (by
      have hn : (0 : ℝ) ≤ (n : ℝ) * (n - 1) := by
        by_cases h : n = 0
        · simp [h]
        · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
          positivity
      positivity))
  have he : a ^ m * b ^ n * (a ^ m)⁻¹ = (a ^ m * b * (a ^ m)⁻¹) ^ n :=
    map_pow (MulAut.conj (a ^ m)) b n
  have hd : L.dist (a ^ m * b ^ n) (q ^ (m * n) * b ^ n * a ^ m) =
      L.dist (a ^ m * b ^ n * (a ^ m)⁻¹) (q ^ (m * n) * b ^ n) := by
    have h := L.dist_mul_right (a ^ m * b ^ n) (q ^ (m * n) * b ^ n * a ^ m) (a ^ m)⁻¹
    simpa only [mul_assoc, mul_inv_cancel, mul_one] using h.symm
  rw [hd, he, pow_mul]
  have htri := L.dist_triangle ((a ^ m * b * (a ^ m)⁻¹) ^ n) ((q ^ m * b) ^ n) ((q ^ m) ^ n * b ^ n)
  have h := htri.trans (add_le_add hp' ht)
  convert h using 1 <;> ring

end PolyCounterexample.Certificate.InvariantLength
