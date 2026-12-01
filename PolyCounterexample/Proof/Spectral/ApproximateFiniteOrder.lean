module

public import PolyCounterexample.Proof.Spectral.ApproximatePowerProducts
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

theorem power_length (a : G) (n : ℕ) : L.value (a ^ n) ≤ (n : ℝ) * L.value a := by
  have h := L.dist_pow a 1 n
  simpa only [one_pow, L.dist_one_right] using h

/-- Reduce a power modulo five, with error bounded by the fifth-power length. -/
theorem power_mod_five (a : G) (n : ℕ) :
    L.dist (a ^ n) (a ^ (n % 5)) ≤ (n / 5 : ℕ) * L.value (a ^ 5) := by
  have he : a ^ n = (a ^ 5) ^ (n / 5) * a ^ (n % 5) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc
    _ = L.dist ((a ^ 5) ^ (n / 5) * a ^ (n % 5)) (1 * a ^ (n % 5)) := by rw [he, one_mul]
    _ = L.value ((a ^ 5) ^ (n / 5)) := by rw [L.dist_mul_right, L.dist_one_right]
    _ ≤ _ := L.power_length _ _

theorem inverse_fourth_distance (a : G) : L.dist a⁻¹ (a ^ 4) = L.value (a ^ 5) := by
  unfold dist
  have he : a⁻¹ * (a ^ 4)⁻¹ = (a ^ 5)⁻¹ := by group
  rw [he, L.inv]

theorem reverse_crossing (a b q : G) :
    L.dist (b * a) (q⁻¹ * a * b) = L.dist (a * b) (q * b * a) := by
  have h := L.dist_mul_left q (b * a) (q⁻¹ * a * b)
  have he : q * (q⁻¹ * a * b) = a * b := by group
  rw [he, ← mul_assoc, L.dist_comm] at h
  exact h.symm

theorem reverse_crossing_fourth (a b q : G) (ε : ℝ)
    (hcross : L.dist (a * b) (q * b * a) ≤ ε)
    (hq : L.value (q ^ 5) ≤ ε) : L.dist (b * a) (q ^ 4 * a * b) ≤ 2 * ε := by
  calc
    _ ≤ L.dist (b * a) (q⁻¹ * a * b) + L.dist (q⁻¹ * a * b) (q ^ 4 * a * b) := L.dist_triangle _ _ _
    _ = L.dist (a * b) (q * b * a) + L.value (q ^ 5) := by
      rw [L.reverse_crossing, L.dist_mul_right, L.dist_mul_right, L.inverse_fourth_distance]
    _ ≤ _ := by linarith

/-- A positive-word reverse crossing suitable for the finite normal-form
algorithm: fourth powers replace inverse central letters. -/
theorem reverse_crossing_powers (a b q : G) (ε : ℝ) (hε : 0 ≤ ε)
    (hcross : L.dist (a * b) (q * b * a) ≤ ε)
    (hqa : L.dist (q * a) (a * q) ≤ ε)
    (hqb : L.dist (q * b) (b * q) ≤ ε)
    (hq : L.value (q ^ 5) ≤ ε) (m n : ℕ) :
    L.dist (b ^ m * a ^ n) (q ^ (4 * (m * n)) * a ^ n * b ^ m) ≤
      (2 * (m : ℝ) * n * (m + n)) * ε := by
  have hcross' : L.dist (b * a) (q ^ 4 * a * b) ≤ 4 * ε :=
    (L.reverse_crossing_fourth a b q ε hcross hq).trans (by linarith)
  have hbq' : L.dist (b * q ^ 4) (q ^ 4 * b) ≤ 4 * ε := by
    have h := L.commute_power_right b q 4
    rw [L.dist_comm (b * q)] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hqb (by norm_num : (0 : ℝ) ≤ 4))
  have hqa' : L.dist (q ^ 4 * a) (a * q ^ 4) ≤ 4 * ε := by
    have h := L.commute_powers q a 4 1
    simp only [pow_one, Nat.cast_one, mul_one] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hqa (by norm_num : (0 : ℝ) ≤ 4))
  have h := L.crossing_powers b a (q ^ 4) (4 * ε) hcross' hbq' hqa' m n
  rw [← pow_mul] at h
  convert h using 1 <;> ring

end PolyCounterexample.Certificate.InvariantLength
