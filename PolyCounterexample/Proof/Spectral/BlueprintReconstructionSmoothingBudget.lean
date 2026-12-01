module

public import PolyCounterexample.Proof.Spectral.FilteringDecay
public import PolyCounterexample.Spec.SectionThree
public import PolyCounterexample.Proof.Rigidity.DyadicArithmetic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open RigidityParameters

private theorem N_bound (q : ℕ) : 2^44 * (8*q+64) ≤ 2^(q+51) := by
  rw [show q+51 = 44+(q+7) by omega, pow_add]
  apply Nat.mul_le_mul_left
  have h : q+1 ≤ 2^q := Nat.lt_two_pow_self
  rw [pow_add]
  omega

private theorem huge_exp (q : ℕ) : 16*q+508 ≤ 2^(32*(q+20)) := by
  calc
    _ ≤ (32*(q+20))+1 := by omega
    _ ≤ _ := Nat.lt_two_pow_self

/-- Bound the root-filtered energy square root by its explicit dyadic budget. -/
theorem sync_beta_budget (q : ℕ) (ε : ℝ) (hε : ε ≤ blueprintReconstructionTolerance q) :
    let N := 2^44 * (8*q+64)
    Real.sqrt ((1 - (1/96 : ℝ))^N + 96 * (2^80 * ε)) ≤ dyadic (8*q+206) := by
  dsimp only
  have hpow : 96 * (16*q+413) ≤ 2^44 * (8*q+64) := by omega
  have hhalf : (1-(1/96 : ℝ))^96 ≤ 1/2 := by
    have h := Filtering.reciprocal_decay (1/96) (by norm_num) (by norm_num) 96
    norm_num1 at h ⊢
  have hd : (1-(1/96 : ℝ))^(2^44*(8*q+64)) ≤ dyadic (16*q+413) := by
    calc
      _ ≤ (1-(1/96 : ℝ))^(96*(16*q+413)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
      _ ≤ (1/2 : ℝ)^(16*q+413) := by rw [pow_mul]; gcongr
      _ = _ := by simp only [one_div, inv_pow, dyadic]
  have hr : 96 * (2^80 * ε) ≤ dyadic (16*q+413) := by
    have he := hε.trans (dyadic_antitone (huge_exp q))
    calc
      _ ≤ (96 * (2:ℝ)^80) * dyadic (16*q+508) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ (2:ℝ)^95 * dyadic (16*q+508) :=
        mul_le_mul_of_nonneg_right (by norm_num) (dyadic_pos _).le
      _ = _ := by rw [mul_comm, show 16*q+508 = 16*q+413+95 by omega, dyadic_mul_cancel]
  apply Real.sqrt_le_iff.mpr
  refine ⟨(dyadic_pos _).le, ?_⟩
  rw [dyadic_pow, show (8*q+206)*2 = 16*q+412 by omega]
  calc
    _ ≤ dyadic (16*q+413) + dyadic (16*q+413) := add_le_add hd hr
    _ = dyadic (16*q+412) := by
      rw [← mul_two, show 16*q+413 = (16*q+412)+1 by omega]
      simpa only [pow_one] using dyadic_mul_cancel (16*q+412) 1

theorem sync_beta_time_budget (q : ℕ) :
    ((2^44*(8*q+64) : ℕ) : ℝ) * dyadic (8*q+206) ≤ dyadic (7*q+155) := by
  calc
    _ ≤ (2:ℝ)^(q+51) * dyadic (8*q+206) :=
      mul_le_mul_of_nonneg_right (cast_le_two_pow (N_bound q)) (dyadic_pos _).le
    _ = _ := by rw [mul_comm, show 8*q+206 = (7*q+155)+(q+51) by omega, dyadic_mul_cancel]

theorem sync_edit_time_budget (q : ℕ) :
    ((2^44*(8*q+64) : ℕ) : ℝ) * (2^42 * (dyadic (4*q+78))^2) ≤ dyadic (7*q+63) := by
  rw [dyadic_pow, show (4*q+78)*2 = (8*q+114)+42 by omega,
    mul_comm (2^42 : ℝ), dyadic_mul_cancel]
  calc
    _ ≤ (2:ℝ)^(q+51) * dyadic (8*q+114) :=
      mul_le_mul_of_nonneg_right (cast_le_two_pow (N_bound q)) (dyadic_pos _).le
    _ = _ := by rw [mul_comm, show 8*q+114 = (7*q+63)+(q+51) by omega, dyadic_mul_cancel]

set_option maxRecDepth 4096 in
/-- Bound the squared near-idempotence defect at synchronization time. -/
theorem sync_defect_budget (q : ℕ) (ε : ℝ) (hε : ε ≤ blueprintReconstructionTolerance q) :
    let N : ℕ := 2^44*(8*q+64)
    let e := (2:ℝ)^42 * (dyadic (4*q+78))^2
    let β := Real.sqrt ((1-(1/96:ℝ))^N + 96*(2^80*ε))
    (3 * (N : ℝ) * e + (N : ℝ) * β)^2 ≤ (dyadic (2*q+16))^7 := by
  dsimp only
  have hβ := (mul_le_mul_of_nonneg_left (sync_beta_budget q ε hε)
    (by positivity : 0 ≤ ((2^44*(8*q+64) : ℕ) : ℝ))).trans (sync_beta_time_budget q)
  have ht := sync_edit_time_budget q
  have hb := hβ.trans (dyadic_antitone (by omega : 7*q+63 ≤ 7*q+155))
  have hf : 4 * dyadic (7*q+63) = dyadic (7*q+61) := by
    rw [mul_comm, show 7*q+63 = 7*q+61+2 by omega]
    exact (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using dyadic_mul_cancel (7*q+61) 2)
  rw [mul_assoc]
  calc
    _ ≤ (4 * dyadic (7*q+63))^2 := by
      apply pow_le_pow_left₀ (add_nonneg
        (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))))
        (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
      exact (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3)) hb).trans_eq (by ring)
    _ = dyadic ((7*q+61)*2) := by rw [hf, dyadic_pow]
    _ ≤ _ := by rw [dyadic_pow]; apply dyadic_antitone; omega

/-- Bound the residual contribution to the final displacement estimate. -/
theorem sync_displacement_residual_budget (q : ℕ) (ε : ℝ) (hε : ε ≤ blueprintReconstructionTolerance q) :
    Real.sqrt (192 * ((2^44*(8*q+64) : ℕ) : ℝ) * ((2:ℝ)^80*ε)) ≤ dyadic (q+1) := by
  have he := hε.trans (dyadic_antitone (huge_exp q))
  have hN := cast_le_two_pow (N_bound q)
  apply Real.sqrt_le_iff.mpr
  refine ⟨(dyadic_pos _).le, ?_⟩
  have h192 : (192:ℝ) ≤ 2^8 := by norm_num
  have hmul : 192 * ((2^44*(8*q+64) : ℕ) : ℝ) * (2:ℝ)^80 ≤ (2:ℝ)^(q+139) := by
    rw [show q+139 = 8+(q+51)+80 by omega, pow_add, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h192 hN (by positivity) (by positivity)) (by positivity)
  rw [← mul_assoc]
  calc
    _ ≤ (2:ℝ)^(q+139) * dyadic (16*q+508) :=
      (mul_le_mul_of_nonneg_left he (by positivity)).trans
        (mul_le_mul_of_nonneg_right hmul (dyadic_pos _).le)
    _ = dyadic (15*q+369) := by
      rw [mul_comm, show 16*q+508 = (15*q+369)+(q+139) by omega, dyadic_mul_cancel]
    _ ≤ _ := by rw [dyadic_pow]; apply dyadic_antitone; omega

end PolyCounterexample.Spectral
