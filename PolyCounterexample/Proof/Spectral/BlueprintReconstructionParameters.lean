module

public import PolyCounterexample.Proof.Spectral.BlueprintBlockParameters
public import PolyCounterexample.Spec.SectionThree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The dyadic scale used in the revised all-precision reconstruction. -/
def reconstructionScale (q : ℕ) : ℕ := 2^(8 * (q + 70))

/-- The expanding-block parameter `t = 2^(-q-70)`. -/
def reconstructionT (q : ℕ) : ℝ := ((2 : ℝ)^(q + 70))⁻¹

/-- The root-filter time. The extra factor `96` only strengthens the decay estimate. -/
def reconstructionTime (q : ℕ) : ℕ := 96 * 2^16 * reconstructionScale q

/-- The exponentially small expanding-block parameter. -/
def reconstructionGamma (q : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((reconstructionT q ^ 8)⁻¹) : ℝ)

/-- The additive root-filter error. -/
def reconstructionB (q : ℕ) : ℝ := reconstructionGamma q^128

lemma reconstructionScale_pos (q : ℕ) : 0 < reconstructionScale q := by
  unfold reconstructionScale
  positivity

lemma reconstructionT_pos (q : ℕ) : 0 < reconstructionT q := by
  unfold reconstructionT
  positivity

lemma reconstructionT_le_two_pow_neg71 (q : ℕ) (hq : 1 ≤ q) :
    reconstructionT q ≤ ((2 : ℝ)^71)⁻¹ := by
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  exact pow_le_pow_right₀ (by norm_num) (show 71 ≤ q + 70 by omega)

lemma reconstructionT_le_half (q : ℕ) (hq : 1 ≤ q) : reconstructionT q ≤ 1 / 2 :=
  (reconstructionT_le_two_pow_neg71 q hq).trans (by norm_num)

set_option maxRecDepth 4000 in
lemma reconstructionT_eighth_inv (q : ℕ) :
    (reconstructionT q ^ 8)⁻¹ = reconstructionScale q := by
  rw [reconstructionT, inv_pow, inv_inv, reconstructionScale, ← pow_mul]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm (q + 70)]

lemma reconstructionGamma_eq (q : ℕ) :
    reconstructionGamma q = (2 : ℝ) ^ (-(reconstructionScale q : ℝ)) := by
  rw [reconstructionGamma, reconstructionT_eighth_inv]

lemma reconstructionGamma_pos (q : ℕ) : 0 < reconstructionGamma q := by
  rw [reconstructionGamma_eq]
  positivity

lemma reconstructionGamma_le_one (q : ℕ) : reconstructionGamma q ≤ 1 := by
  rw [reconstructionGamma_eq]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _))

lemma reconstructionGamma_small (q : ℕ) : reconstructionGamma q ≤ ((2 : ℝ)^15)⁻¹ := by
  rw [reconstructionGamma, Real.rpow_neg (by norm_num)]
  apply inv_le_inv₀ (by positivity) (by positivity) |>.2
  rw [reconstructionT_eighth_inv, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact_mod_cast (show 15 ≤ reconstructionScale q from
    (show 15 ≤ 2^4 by norm_num).trans
      (pow_le_pow_right₀ (by omega) (show 4 ≤ 8 * (q + 70) by omega)))

lemma reconstructionGamma_pow_antitone (q : ℕ) {m n : ℕ} (h : n ≤ m) :
    reconstructionGamma q^m ≤ reconstructionGamma q^n :=
  pow_le_pow_of_le_one (reconstructionGamma_pos q).le (reconstructionGamma_le_one q) h

lemma reconstructionGamma_pow512_le (q : ℕ) :
    reconstructionGamma q^512 ≤ ((2 : ℝ)^80)⁻¹ := by
  calc
    reconstructionGamma q^512 ≤ reconstructionGamma q^6 :=
      reconstructionGamma_pow_antitone q (by omega)
    _ ≤ (((2 : ℝ)^15)⁻¹)^6 := pow_le_pow_left₀ (reconstructionGamma_pos q).le
      (reconstructionGamma_small q) 6
    _ = ((2 : ℝ)^90)⁻¹ := by rw [inv_pow, ← pow_mul]
    _ ≤ ((2 : ℝ)^80)⁻¹ := inv_le_inv₀ (by positivity) (by positivity) |>.2
      (pow_le_pow_right₀ (by norm_num) (by omega))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma reconstructionGamma_pow_eq_rpow (q : ℕ) (n : ℕ) :
    reconstructionGamma q^n = (2 : ℝ) ^ (-(n : ℝ) * reconstructionScale q) := by
  rw [reconstructionGamma_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact congrArg (fun x : ℝ => (2 : ℝ) ^ x) (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
lemma blueprintReconstructionTolerance_le (q : ℕ) :
    blueprintReconstructionTolerance q ≤ reconstructionGamma q^1024 := by
  have hexponent : 2^10 * reconstructionScale q ≤ 2^(32 * (q + 20)) := by
    rw [reconstructionScale, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [blueprintReconstructionTolerance, reconstructionGamma_pow_eq_rpow]
  rw [show (2 : ℝ) ^ (-((1024 : ℕ) : ℝ) * reconstructionScale q) =
    (2 : ℝ) ^ (-((2^10 * reconstructionScale q : ℕ) : ℝ)) by
      rw [Nat.cast_mul, neg_mul, show (2^10 : ℕ) = 1024 by decide]]
  rw [show ((2 : ℝ)^(2^(32 * (q + 20)) : ℕ))⁻¹ =
    (2 : ℝ) ^ (-((2^(32 * (q + 20)) : ℕ) : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (Nat.cast_le.mpr hexponent)

lemma reconstructionB_pos (q : ℕ) : 0 < reconstructionB q :=
  pow_pos (reconstructionGamma_pos q) 128

lemma reconstructionB_sq (q : ℕ) :
    reconstructionB q^2 = reconstructionGamma q^256 := by
  rw [reconstructionB, ← pow_mul]

lemma reconstructionB_le_eta (q : ℕ) (hq : 1 ≤ q) :
    reconstructionB q ≤ (2 : ℝ)^42 * reconstructionT q^2 := by
  have hgamma := blueprint_block_gamma_le_t24 (reconstructionT_pos q)
    (reconstructionT_le_two_pow_neg71 q hq)
  have ht0 := reconstructionT_pos q
  have ht1 : reconstructionT q ≤ 1 := (reconstructionT_le_half q hq).trans (by norm_num)
  calc
    reconstructionB q ≤ reconstructionGamma q := by
      change reconstructionGamma q^128 ≤ reconstructionGamma q
      simpa using reconstructionGamma_pow_antitone q (show 1 ≤ 128 by omega)
    _ ≤ reconstructionT q^24 := hgamma
    _ ≤ reconstructionT q^2 := pow_le_pow_of_le_one ht0.le ht1 (show 2 ≤ 24 by omega)
    _ ≤ (2 : ℝ)^42 * reconstructionT q^2 := by
      have : 0 ≤ reconstructionT q^2 := sq_nonneg _
      nlinarith [show (1 : ℝ) ≤ 2^42 by norm_num]

lemma reconstruction_final_distance_budget (q : ℕ) :
    (2 : ℝ)^68 * reconstructionT q = ((2 : ℝ)^(q + 2))⁻¹ := by
  rw [reconstructionT, show q + 70 = 68 + (q + 2) by omega, pow_add, mul_inv_rev,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 68 (by norm_num : (2 : ℝ) ≠ 0)), mul_one]

lemma reconstruction_final_commutator_budget (q : ℕ) :
    (2 : ℝ)^37 * reconstructionT q = ((2 : ℝ)^(q + 33))⁻¹ := by
  rw [reconstructionT, show q + 70 = 37 + (q + 33) by omega, pow_add, mul_inv_rev,
    mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 37 (by norm_num : (2 : ℝ) ≠ 0)), mul_one]

end PolyCounterexample.Spectral
