module

public import PolyCounterexample.Proof.Certificates.ApproximateWords
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

@[simp] theorem dist_one_right (a : G) : L.dist a 1 = L.value a := by simp [dist]

theorem dist_mul_mul (a b c d : G) : L.dist (a * b) (c * d) ≤ L.dist a c + L.dist b d := by
  calc
    _ ≤ L.dist (a * b) (c * b) + L.dist (c * b) (c * d) := L.dist_triangle _ _ _
    _ = _ := by rw [L.dist_mul_right, L.dist_mul_left]

theorem dist_pow (a b : G) (n : ℕ) : L.dist (a ^ n) (b ^ n) ≤ (n : ℝ) * L.dist a b := by
  induction n with
  | zero => simp [L.dist_self]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h := (L.dist_mul_mul (a ^ n) a (b ^ n) b).trans (add_le_add ih (le_refl _))
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h

theorem dist_conjugate (a b c : G) :
    L.dist (a * b * a⁻¹) (a * c * a⁻¹) = L.dist b c := by
  rw [L.dist_mul_right, L.dist_mul_left]

theorem conjugate_self_error (a b : G) : L.dist (a * b * a⁻¹) b ≤ 2 * L.value a := by
  calc
    _ ≤ L.dist (a * b * a⁻¹) (b * a⁻¹) + L.dist (b * a⁻¹) b := L.dist_triangle _ _ _
    _ = L.value a + L.value a := by
      rw [L.dist_mul_right]
      have h₁ : L.dist (a * b) b = L.dist (a * b) (1 * b) := by rw [one_mul]
      have h₂ : L.dist (b * a⁻¹) b = L.dist (b * a⁻¹) (b * 1) := by rw [mul_one]
      rw [h₁, h₂, L.dist_mul_right, L.dist_mul_left, L.dist_one_right,
        L.dist_one_right, L.inv]
    _ = _ := by ring

/-- Repeated conjugation accumulates the triangular number of errors. -/
theorem conjugate_power_error (a b q : G) (ε : ℝ)
    (hcross : L.dist (a * b * a⁻¹) (q * b) ≤ ε)
    (hcenter : L.dist (a * q * a⁻¹) q ≤ ε) (n : ℕ) :
    L.dist (a ^ n * b * (a ^ n)⁻¹) (q ^ n * b) ≤
      ((n : ℝ) * (n + 1) / 2) * ε := by
  induction n with
  | zero => simp [L.dist_self]
  | succ n ih =>
    have hpow : L.dist ((a * q * a⁻¹) ^ n) (q ^ n) ≤ (n : ℝ) * ε :=
      (L.dist_pow _ _ n).trans (mul_le_mul_of_nonneg_left hcenter (Nat.cast_nonneg _))
    have he : a * (q ^ n * b) * a⁻¹ = (a * q * a⁻¹) ^ n * (a * b * a⁻¹) :=
      (map_mul (MulAut.conj a) (q ^ n) b).trans
        (congrArg (fun t => t * (a * b * a⁻¹)) (map_pow (MulAut.conj a) q n))
    have hn : a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ =
        a * (a ^ n * b * (a ^ n)⁻¹) * a⁻¹ := by
      simp only [pow_succ', mul_inv_rev, mul_assoc]
    calc
      _ ≤ L.dist (a ^ (n + 1) * b * (a ^ (n + 1))⁻¹) (a * (q ^ n * b) * a⁻¹) +
          L.dist (a * (q ^ n * b) * a⁻¹) (q ^ (n + 1) * b) := L.dist_triangle _ _ _
      _ = L.dist (a ^ n * b * (a ^ n)⁻¹) (q ^ n * b) +
          L.dist ((a * q * a⁻¹) ^ n * (a * b * a⁻¹)) (q ^ n * (q * b)) := by
        rw [hn, L.dist_conjugate, he, pow_succ]
        simp only [mul_assoc]
      _ ≤ ((n : ℝ) * (n + 1) / 2) * ε + ((n : ℝ) * ε + ε) :=
        add_le_add ih ((L.dist_mul_mul _ _ _ _).trans (add_le_add hpow hcross))
      _ = _ := by push_cast; ring

/-- The numerical estimate behind Lemma 3.1, valid for every invariant length. -/
theorem commutator_fifth_power (a b q : G) (ε : ℝ)
    (hcross : L.dist (a * b * a⁻¹) (q * b) ≤ ε)
    (hcenter : L.dist (a * q * a⁻¹) q ≤ ε)
    (hpower : L.value (a ^ 5) ≤ ε) : L.value (q ^ 5) ≤ 17 * ε := by
  have hstep := L.conjugate_power_error a b q ε hcross hcenter 5
  have hreturn := (L.conjugate_self_error (a ^ 5) b).trans
    (mul_le_mul_of_nonneg_left hpower (by norm_num : (0 : ℝ) ≤ 2))
  have htriangle := L.dist_triangle (q ^ 5 * b) (a ^ 5 * b * (a ^ 5)⁻¹) b
  rw [L.dist_comm (q ^ 5 * b) (a ^ 5 * b * (a ^ 5)⁻¹)] at htriangle
  have he : L.dist (q ^ 5 * b) b = L.value (q ^ 5) := by
    calc
      _ = L.dist (q ^ 5 * b) (1 * b) := by rw [one_mul]
      _ = _ := by rw [L.dist_mul_right, L.dist_one_right]
  rw [he] at htriangle
  norm_num at hstep
  linarith

end PolyCounterexample.Certificate.InvariantLength
