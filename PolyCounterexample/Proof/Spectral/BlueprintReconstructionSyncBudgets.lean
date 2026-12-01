module

public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

set_option maxRecDepth 4000

/-- The precision at which the root filter is run in the high-precision synchronization step. -/
def reconstructionSyncPrecision (q : ℕ) : ℕ := 4 * q + 8

/-- The expanding-block parameter in the high-precision synchronization step. -/
def reconstructionSyncT (q : ℕ) : ℝ := reconstructionT (reconstructionSyncPrecision q)

/-- The synchronization time. The constant `64` makes the first decay budget immediate. -/
def reconstructionSyncN (q : ℕ) : ℕ := 2^44 * (8 * q + 64)

/-- The target accuracy of the high-precision synchronization step. -/
def reconstructionSyncRho (q : ℕ) : ℝ := ((2 : ℝ)^(2 * q + 16))⁻¹

lemma reconstructionSyncPrecision_pos (q : ℕ) : 1 ≤ reconstructionSyncPrecision q := by
  unfold reconstructionSyncPrecision
  omega

lemma reconstructionSyncT_pos (q : ℕ) : 0 < reconstructionSyncT q :=
  reconstructionT_pos _

lemma reconstructionSyncT_le_half (q : ℕ) : reconstructionSyncT q ≤ 1 / 2 :=
  reconstructionT_le_half _ (reconstructionSyncPrecision_pos q)

lemma reconstructionSyncRho_pos (q : ℕ) : 0 < reconstructionSyncRho q := by
  unfold reconstructionSyncRho
  positivity

lemma reconstructionSyncRho_le_one (q : ℕ) : reconstructionSyncRho q ≤ 1 := by
  unfold reconstructionSyncRho
  exact inv_le_one₀ (by positivity) |>.2 (one_le_pow₀ (by norm_num))

lemma reconstructionSyncT_eq (q : ℕ) :
    reconstructionSyncT q = ((2 : ℝ)^(4 * q + 78))⁻¹ := by
  rw [reconstructionSyncT, reconstructionT, reconstructionSyncPrecision]

lemma reconstructionSyncRho_pow (q n : ℕ) :
    reconstructionSyncRho q^n = ((2 : ℝ)^(n * (2 * q + 16)))⁻¹ := by
  rw [reconstructionSyncRho, inv_pow, ← pow_mul]
  congr 2
  ring

lemma reconstructionSyncT_sq (q : ℕ) :
    reconstructionSyncT q^2 = ((2 : ℝ)^(8 * q + 156))⁻¹ := by
  rw [reconstructionSyncT_eq, inv_pow, ← pow_mul]
  congr 2
  omega

lemma reconstructionSyncN_cast (q : ℕ) :
    (reconstructionSyncN q : ℝ) = 2^44 * (8 * (q : ℝ) + 64) := by
  unfold reconstructionSyncN
  push_cast
  ring

lemma reconstructionSync_root_markov_decay (p : ℕ) :
    (1 - (1 / 96 : ℝ))^(reconstructionTime p) ≤ reconstructionGamma p^512 := by
  calc
    (1 - (1 / 96 : ℝ))^(reconstructionTime p) ≤
        (Real.exp (-(1 / 96 : ℝ)))^(reconstructionTime p) :=
      pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((reconstructionTime p : ℝ) * (-(1 / 96 : ℝ))) := by
      rw [Real.exp_nat_mul]
    _ = Real.exp (-(65536 * (reconstructionScale p : ℝ))) := by
      congr 1
      unfold reconstructionTime
      push_cast
      ring
    _ = (Real.exp 1) ^ (-(65536 * (reconstructionScale p : ℝ)) : ℝ) := by
      rw [Real.exp_one_rpow]
    _ ≤ (2 : ℝ) ^ (-(65536 * (reconstructionScale p : ℝ)) : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Real.exp_one_gt_d9])
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ ≤ (2 : ℝ) ^ (-(512 * (reconstructionScale p : ℝ)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hS : (0 : ℝ) ≤ reconstructionScale p := Nat.cast_nonneg _
      nlinarith
    _ = reconstructionGamma p^512 := by
      rw [reconstructionGamma_pow_eq_rpow]
      congr 1
      ring

lemma reconstructionSync_root_time_gamma_le (p : ℕ) :
    192 * (reconstructionTime p : ℝ) * reconstructionGamma p^256 ≤ 1 := by
  let S := reconstructionScale p
  have hS : 1 ≤ S := reconstructionScale_pos p
  have htime : reconstructionTime p ≤ 2^(32 * S) := by
    calc
      reconstructionTime p ≤ 2^7 * 2^16 * 2^S := by
        unfold reconstructionTime
        gcongr
        · norm_num
        · exact S.lt_two_pow_self.le
      _ = 2^(S + 23) := by rw [pow_add]; norm_num; ring
      _ ≤ 2^(32 * S) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnat : 192 * reconstructionTime p ≤ 2^(255 * S) := by
    calc
      192 * reconstructionTime p ≤ 2^8 * 2^(32 * S) := Nat.mul_le_mul (by norm_num) htime
      _ = 2^(8 + 32 * S) := by rw [pow_add]
      _ ≤ 2^(255 * S) := Nat.pow_le_pow_right (by omega) (by omega)
  have htime_real : 192 * (reconstructionTime p : ℝ) ≤ (2 : ℝ)^(((255 * S : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  calc
    192 * (reconstructionTime p : ℝ) * reconstructionGamma p^256 ≤
        (2 : ℝ)^(((255 * S : ℕ) : ℝ)) * reconstructionGamma p^256 :=
      mul_le_mul_of_nonneg_right htime_real (pow_nonneg (reconstructionGamma_pos p).le _)
    _ = (2 : ℝ)^(((255 * S : ℕ) : ℝ)) * (2 : ℝ)^(-(256 : ℝ) * S) := by
      rw [reconstructionGamma_pow_eq_rpow]
      rfl
    _ = (2 : ℝ)^((((255 * S : ℕ) : ℝ)) + (-(256 : ℝ) * S)) := by
      rw [Real.rpow_add (by norm_num)]
    _ = (2 : ℝ)^(-(S : ℝ)) := by
      congr 1
      push_cast
      ring
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg _))

lemma reconstructionSync_residual_le (q : ℕ) {ε : ℝ}
    (hsmall : ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024) :
    2^80 * ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^512 := by
  let p := reconstructionSyncPrecision q
  have hγ0 : 0 ≤ reconstructionGamma p^512 := pow_nonneg (reconstructionGamma_pos p).le _
  have hmul : (2 : ℝ)^80 * reconstructionGamma p^512 ≤ 1 := by
    calc
      (2 : ℝ)^80 * reconstructionGamma p^512 ≤ (2 : ℝ)^80 * ((2 : ℝ)^80)⁻¹ :=
        mul_le_mul_of_nonneg_left (reconstructionGamma_pow512_le p) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc
    2^80 * ε ≤ 2^80 * reconstructionGamma p^1024 :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = ((2 : ℝ)^80 * reconstructionGamma p^512) * reconstructionGamma p^512 := by ring
    _ ≤ 1 * reconstructionGamma p^512 := mul_le_mul_of_nonneg_right hmul hγ0
    _ = reconstructionGamma p^512 := one_mul _

lemma reconstructionSync_time_residual_le (q : ℕ) {ε : ℝ}
    (hsmall : ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024) :
    192 * (reconstructionTime (reconstructionSyncPrecision q) : ℝ) * (2^80 * ε) ≤
      reconstructionGamma (reconstructionSyncPrecision q)^256 := by
  let p := reconstructionSyncPrecision q
  have hr := reconstructionSync_residual_le q hsmall
  have htime := reconstructionSync_root_time_gamma_le p
  calc
    192 * (reconstructionTime p : ℝ) * (2^80 * ε) ≤
        192 * (reconstructionTime p : ℝ) * reconstructionGamma p^512 :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (192 * (reconstructionTime p : ℝ) * reconstructionGamma p^256) *
        reconstructionGamma p^256 := by ring
    _ ≤ 1 * reconstructionGamma p^256 :=
      mul_le_mul_of_nonneg_right htime (pow_nonneg (reconstructionGamma_pos p).le _)
    _ = reconstructionGamma p^256 := one_mul _

/-- The three numerical hypotheses needed to apply the root-filter energy iteration. -/
theorem reconstructionSync_root_filter_budgets (q : ℕ) {ε : ℝ}
    (hsmall : ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024) :
    2^80 * ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^512 ∧
      (1 - (1 / 96 : ℝ))^(reconstructionTime (reconstructionSyncPrecision q)) ≤
        reconstructionGamma (reconstructionSyncPrecision q)^512 ∧
      192 * (reconstructionTime (reconstructionSyncPrecision q) : ℝ) * (2^80 * ε) ≤
        reconstructionGamma (reconstructionSyncPrecision q)^256 :=
  ⟨reconstructionSync_residual_le q hsmall, reconstructionSync_root_markov_decay _,
    reconstructionSync_time_residual_le q hsmall⟩

/-- The scalar-gap decay at the synchronization time is at most `ρ^4`. -/
theorem reconstructionSync_gap_decay (q : ℕ) :
    (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) ≤ reconstructionSyncRho q^4 := by
  calc
    (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) ≤
        (Real.exp (-((2 : ℝ)^44)⁻¹))^(reconstructionSyncN q) :=
      pow_le_pow_left₀ (by positivity) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((reconstructionSyncN q : ℝ) * (-((2 : ℝ)^44)⁻¹)) := by
      rw [Real.exp_nat_mul]
    _ = Real.exp (-(8 * (q : ℝ) + 64)) := by
      congr 1
      rw [reconstructionSyncN_cast]
      field_simp
    _ = (Real.exp 1) ^ (-(8 * (q : ℝ) + 64) : ℝ) := by
      rw [Real.exp_one_rpow]
    _ ≤ (2 : ℝ) ^ (-(8 * (q : ℝ) + 64) : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Real.exp_one_gt_d9])
      exact neg_nonpos.mpr (by positivity)
    _ = reconstructionSyncRho q^4 := by
      rw [reconstructionSyncRho_pow,
        show -(8 * (q : ℝ) + 64) = -(((8 * q + 64 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      congr 2
      omega

/-- The Markov decay is much smaller than the scalar-gap target. -/
theorem reconstructionSync_markov_decay (q : ℕ) :
    (1 - (1 / 96 : ℝ))^(reconstructionSyncN q) ≤ reconstructionSyncRho q^16 := by
  have hN : (32 * (q : ℝ) + 256) ≤ (reconstructionSyncN q : ℝ) / 96 := by
    rw [reconstructionSyncN_cast]
    norm_num
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  calc
    (1 - (1 / 96 : ℝ))^(reconstructionSyncN q) ≤
        (Real.exp (-(1 / 96 : ℝ)))^(reconstructionSyncN q) :=
      pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((reconstructionSyncN q : ℝ) * (-(1 / 96 : ℝ))) := by
      rw [Real.exp_nat_mul]
    _ = (Real.exp 1) ^ (-((reconstructionSyncN q : ℝ) / 96) : ℝ) := by
      rw [Real.exp_one_rpow]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (-((reconstructionSyncN q : ℝ) / 96) : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Real.exp_one_gt_d9])
      exact neg_nonpos.mpr (by positivity)
    _ ≤ (2 : ℝ) ^ (-(32 * (q : ℝ) + 256) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg hN
    _ = reconstructionSyncRho q^16 := by
      rw [reconstructionSyncRho_pow,
        show -(32 * (q : ℝ) + 256) = -(((32 * q + 256 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      congr 2
      omega

lemma reconstructionSync_markov_decay_rho_four (q : ℕ) :
    (1 - (1 / 96 : ℝ))^(reconstructionSyncN q) ≤ reconstructionSyncRho q^4 :=
  (reconstructionSync_markov_decay q).trans
    (pow_le_pow_of_le_one (reconstructionSyncRho_pos q).le
      (reconstructionSyncRho_le_one q) (by omega))

lemma reconstructionSync_residual_rho_four (q : ℕ) {ε : ℝ}
    (hsmall : ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024) :
    2^80 * ε ≤ reconstructionSyncRho q^4 := by
  let p := reconstructionSyncPrecision q
  let t := reconstructionSyncT q
  have hp : 1 ≤ p := reconstructionSyncPrecision_pos q
  have ht0 : 0 < t := reconstructionSyncT_pos q
  have ht1 : t ≤ 1 := (reconstructionSyncT_le_half q).trans (by norm_num)
  have hγ : reconstructionGamma p ≤ t^2 := by
    calc
      reconstructionGamma p ≤ t^24 := blueprint_block_gamma_le_t24 ht0
        (reconstructionT_le_two_pow_neg71 p hp)
      _ ≤ t^2 := pow_le_pow_of_le_one ht0.le ht1 (by omega)
  have hγ1024 : reconstructionGamma p^1024 ≤ t^2 := by
    calc
      reconstructionGamma p^1024 ≤ reconstructionGamma p^1 :=
        reconstructionGamma_pow_antitone p (by omega)
      _ = reconstructionGamma p := pow_one _
      _ ≤ t^2 := hγ
  have hε : ε ≤ t^2 := hsmall.trans hγ1024
  calc
    2^80 * ε ≤ 2^80 * t^2 := mul_le_mul_of_nonneg_left hε (by positivity)
    _ = ((2 : ℝ)^(8 * q + 76))⁻¹ := by
      dsimp [t]
      rw [reconstructionSyncT_sq, show 8 * q + 156 = 80 + (8 * q + 76) by omega, pow_add]
      field_simp
    _ ≤ ((2 : ℝ)^(8 * q + 64))⁻¹ := by
      apply inv_le_inv₀ (by positivity) (by positivity) |>.2
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = reconstructionSyncRho q^4 := by
      rw [reconstructionSyncRho_pow]
      congr 2
      omega

lemma reconstructionSync_main_eq (q : ℕ) :
    3 * (reconstructionSyncN q : ℝ) * 2^42 * reconstructionSyncT q^2 =
      (3 * (8 * (q : ℝ) + 64) / 64) * reconstructionSyncRho q^4 := by
  rw [reconstructionSyncN_cast, reconstructionSyncT_sq, reconstructionSyncRho_pow,
    show 8 * q + 156 = 86 + (8 * q + 70) by omega, pow_add]
  norm_num
  field_simp
  ring

lemma reconstructionSync_polynomial_factor (q : ℕ) (hq : 1 ≤ q) :
    ((3 * (8 * (q : ℝ) + 64) / 64 + 3)^2) * reconstructionSyncRho q ≤ 1 := by
  have hqpow_nat : q ≤ 2^q := (Nat.lt_two_pow_self (n := q)).le
  have hqpow : (q : ℝ) ≤ (2 : ℝ)^q := by exact_mod_cast hqpow_nat
  have htwo : (2 : ℝ) ≤ 2^q := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hq
  have hC0 : 0 ≤ 3 * (8 * (q : ℝ) + 64) / 64 + 3 := by positivity
  have hC : 3 * (8 * (q : ℝ) + 64) / 64 + 3 ≤ 64 * (2 : ℝ)^q := by
    nlinarith
  calc
    ((3 * (8 * (q : ℝ) + 64) / 64 + 3)^2) * reconstructionSyncRho q ≤
        ((64 * (2 : ℝ)^q)^2) * reconstructionSyncRho q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 hC 2)
        (reconstructionSyncRho_pos q).le
    _ = 1 / 16 := by
      rw [reconstructionSyncRho, mul_pow, ← pow_mul,
        show 2 * q + 16 = q * 2 + 16 by omega, pow_add]
      field_simp
      norm_num
    _ ≤ 1 := by norm_num

/-- The squared total synchronization budget, including both decay terms and the root residual. -/
theorem reconstructionSync_total_error_sq_le (q : ℕ) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024) :
    (3 * (reconstructionSyncN q : ℝ) * 2^42 * reconstructionSyncT q^2 + 2^80 * ε +
      (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) +
      (1 - (1 / 96 : ℝ))^(reconstructionSyncN q))^2 ≤ reconstructionSyncRho q^7 := by
  let ρ := reconstructionSyncRho q
  let C := 3 * (8 * (q : ℝ) + 64) / 64 + 3
  have hρ0 : 0 < ρ := reconstructionSyncRho_pos q
  have hleft : 0 ≤ 3 * (reconstructionSyncN q : ℝ) * 2^42 * reconstructionSyncT q^2 +
      2^80 * ε + (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) +
      (1 - (1 / 96 : ℝ))^(reconstructionSyncN q) := by
    positivity
  have hsum : 3 * (reconstructionSyncN q : ℝ) * 2^42 * reconstructionSyncT q^2 + 2^80 * ε +
      (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) +
      (1 - (1 / 96 : ℝ))^(reconstructionSyncN q) ≤ C * ρ^4 := by
    rw [reconstructionSync_main_eq]
    have hr := reconstructionSync_residual_rho_four q hsmall
    have hg := reconstructionSync_gap_decay q
    have hm := reconstructionSync_markov_decay_rho_four q
    dsimp [C, ρ]
    linarith
  have hfactor : C^2 * ρ ≤ 1 := reconstructionSync_polynomial_factor q hq
  calc
    (3 * (reconstructionSyncN q : ℝ) * 2^42 * reconstructionSyncT q^2 + 2^80 * ε +
      (1 - ((2 : ℝ)^44)⁻¹)^(reconstructionSyncN q) +
      (1 - (1 / 96 : ℝ))^(reconstructionSyncN q))^2 ≤ (C * ρ^4)^2 :=
        pow_le_pow_left₀ hleft hsum 2
    _ = (C^2 * ρ) * ρ^7 := by ring
    _ ≤ 1 * ρ^7 := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hρ0.le _)
    _ = ρ^7 := one_mul _

end PolyCounterexample.Spectral
