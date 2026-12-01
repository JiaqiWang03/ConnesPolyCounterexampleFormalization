module

public import PolyCounterexample.Proof.Spectral.FilteringDecay
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FilteringParameters

open Spectral.Filtering

variable {m : ℕ} [NeZero m] {lam theta : ℝ}

theorem kappa_pos (h : 0 < lam) : 0 < kappa lam := by unfold kappa; positivity

theorem kappa_lt_half (h : lam < 1) : kappa lam < 1 / 2 := by unfold kappa; linarith

theorem kappa_lt_one (h : lam < 1) : kappa lam < 1 := (kappa_lt_half h).trans (by norm_num)

theorem c_pos (h : 0 < lam) : 0 < c lam := by
  have := kappa_pos h
  unfold c
  positivity

theorem c_le_kappa (h0 : 0 < lam) (h1 : lam < 1) : c lam ≤ kappa lam := by
  have hk0 := kappa_pos h0
  have hk1 := kappa_lt_one h1
  unfold c
  nlinarith

theorem c_lt_one (h0 : 0 < lam) (h1 : lam < 1) : c lam < 1 :=
  (c_le_kappa h0 h1).trans_lt (kappa_lt_one h1)

theorem N_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < N lam theta := by
  have hc : 0 < ⌈1 / c lam⌉₊ := by
    have := (Nat.one_le_ceil_iff).mpr (one_div_pos.mpr (c_pos hl))
    omega
  have hd : 0 < dyadicCeil (16 / theta) := dyadicCeil_pos _ ((lt_div_iff₀ ht).mpr (by linarith))
  exact Nat.mul_pos hc hd

theorem r_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < r lam theta := by
  have hn : (0 : ℝ) < N lam theta := by exact_mod_cast N_pos hl ht ht1
  unfold r
  positivity

theorem C0_pos (hl : 0 < lam) : 0 < C0 lam := by
  have := kappa_pos hl
  unfold C0
  positivity

theorem K0_pos (hl : 0 < lam) : 0 < K0 m lam := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have hk := kappa_pos hl
  unfold K0 kappaPrime
  positivity

theorem Kb_pos (hl : 0 < lam) : 0 < Kb m lam := by
  have := K0_pos (m := m) hl
  unfold Kb
  positivity

theorem Kgamma_pos (hl : 0 < lam) : 0 < Kgamma m lam := by
  have := K0_pos (m := m) hl
  have := kappa_pos hl
  unfold Kgamma
  positivity

theorem b_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < b m lam theta := by
  have := r_pos hl ht ht1
  have := Kb_pos (m := m) hl
  unfold b
  positivity

theorem a_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < a m lam theta := by
  have := r_pos hl ht ht1
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  unfold a
  positivity

theorem gamma_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    0 < gamma m lam theta := by
  have := kappa_pos hl
  have := r_pos hl ht ht1
  have := Kgamma_pos (m := m) hl
  have := b_pos (m := m) hl ht ht1
  have := a_pos (m := m) hl ht ht1
  unfold gamma
  positivity

theorem gamma_le_quarter : gamma m lam theta ≤ 1 / 4 := min_le_left _ _

theorem gamma_le_kappa_sq : gamma m lam theta ≤ (kappa lam)^2 / 2^20 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem gamma_le_kappa_prime (hl0 : 0 < lam) (hl1 : lam < 1) :
    gamma m lam theta ≤ kappa lam / 1024 := by
  have hk0 := kappa_pos hl0
  have hk1 := kappa_lt_one hl1
  have hg := gamma_le_kappa_sq (m := m) (lam := lam) (theta := theta)
  nlinarith

theorem v_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < v m lam theta := by
  have := r_pos hl ht ht1
  have := C0_pos hl
  have := gamma_pos (m := m) hl ht ht1
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  unfold v
  positivity

theorem alpha_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    0 < alpha m lam theta := by
  have := v_pos (m := m) hl ht ht1
  unfold alpha
  positivity

theorem alpha_le_quarter (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    alpha m lam theta ≤ 1 / 4 := by
  have h0 := v_pos (m := m) hl ht ht1
  have h1 : v m lam theta ≤ 1 / 2 := min_le_left _ _
  unfold alpha
  nlinarith

theorem nine_alpha_le_gamma (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    9 * alpha m lam theta ≤ (gamma m lam theta)^16 := by
  have h0 := v_pos (m := m) hl ht ht1
  have h1 : v m lam theta ≤ (gamma m lam theta)^8 / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2 : 0 ≤ (gamma m lam theta)^8 := by positivity
  have hs : (v m lam theta)^2 ≤ ((gamma m lam theta)^8 / 3)^2 := by nlinarith
  unfold alpha
  nlinarith [show ((gamma m lam theta)^8)^2 = (gamma m lam theta)^16 by ring]

theorem beta_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    0 < beta m lam theta := by
  have := alpha_pos (m := m) hl ht ht1
  unfold beta
  positivity

theorem beta_le_theta : beta m lam theta ≤ theta / 16 := min_le_left _ _

theorem beta_le_alpha : beta m lam theta ≤ (alpha m lam theta)^2 / 64 := min_le_right _ _

theorem L_ge_N : N lam theta ≤ L m lam theta := le_max_left _ _

theorem L_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : 0 < L m lam theta :=
  (N_pos hl ht ht1).trans_le L_ge_N

theorem mu_pos (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    0 < mu m lam theta := by
  have := beta_pos (m := m) hl ht ht1
  have hn : (0 : ℝ) < L m lam theta := by exact_mod_cast L_pos (m := m) hl ht ht1
  unfold mu
  positivity

theorem mu_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    (L m lam theta : ℝ)^2 * mu m lam theta = (beta m lam theta)^2 / 4 := by
  have hn : (0 : ℝ) < L m lam theta := by exact_mod_cast L_pos (m := m) hl ht ht1
  unfold mu
  field_simp

theorem rho_nonneg : 0 ≤ rho lam := sq_nonneg _

theorem rho_lt_one (hl0 : 0 < lam) (hl1 : lam < 1) : rho lam < 1 := by
  have hk := kappa_lt_one hl1
  have hp : 0 < (1 - lam) / (1 - kappa lam) := div_pos (by linarith) (by linarith)
  have hq : (1 - lam) / (1 - kappa lam) < 1 := by
    rw [div_lt_one (by linarith : 0 < 1 - kappa lam)]
    unfold kappa
    linarith
  unfold rho
  nlinarith

theorem N_decay_c (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) :
    (1 - c lam)^(N lam theta) ≤ theta / 16 := by
  have he := dyadic_decay (c lam) (theta / 16) (c_pos hl0) (c_lt_one hl0 hl1).le
    (by positivity)
  simpa only [one_div_div, N] using he

theorem N_decay_kappa (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) :
    (1 - kappa lam)^(N lam theta) ≤ theta / 16 :=
  (pow_le_pow_left₀ (by linarith [kappa_lt_one hl1])
    (by linarith [c_le_kappa hl0 hl1]) _).trans (N_decay_c hl0 hl1 ht)

theorem L_decay (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1) :
    (1 - kappa lam)^(L m lam theta) ≤ beta m lam theta / 2 := by
  have hk := kappa_pos hl0
  have hb := beta_pos (m := m) hl0 ht ht1
  have hceil : 2 / (kappa lam * beta m lam theta) ≤ (L m lam theta : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (N lam theta)
      ⌈2 / (kappa lam * beta m lam theta)⌉₊))
  have hc := (div_le_iff₀ (mul_pos hk hb)).mp hceil
  apply decay_of_budget _ _ hk.le (kappa_lt_one hl1).le (by positivity)
  nlinarith

theorem mcut_decay (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1) :
    (rho lam)^(mcut m lam theta) ≤ kappa lam * mu m lam theta / 2 := by
  have hk := kappa_pos hl0
  have hm := mu_pos (m := m) hl0 ht ht1
  have he := dyadic_decay (1 - rho lam) (kappa lam * mu m lam theta / 2)
    (by linarith [rho_lt_one hl0 hl1]) (by linarith [rho_nonneg (lam := lam)]) (by positivity)
  simpa only [sub_sub_cancel, one_div_div, mcut] using he

theorem delta_pos (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1) :
    0 < delta m lam theta := by
  have := kappa_pos hl0
  have := mu_pos (m := m) hl0 ht ht1
  have : 0 < 1 - kappa lam := by linarith [kappa_lt_one hl1]
  unfold delta
  positivity

theorem epsilon_pos (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1)
    {C : ℝ} (hC : 0 ≤ C) : 0 < epsilon m lam C theta := by
  have := delta_pos (m := m) hl0 hl1 ht ht1
  unfold epsilon
  positivity

theorem rho_pow_identity (hl1 : lam < 1) (n : ℕ) :
    (rho lam)^n * (1 - kappa lam)^(2 * n) = (1 - lam)^(2 * n) := by
  have hk : 1 - kappa lam ≠ 0 := by linarith [kappa_lt_one hl1]
  rw [rho, ← pow_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hk)]

theorem high_spectral_decay (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1) :
    (1 - lam)^(2 * mcut m lam theta) ≤ delta m lam theta := by
  have hk : 0 ≤ 1 - kappa lam := by linarith [kappa_lt_one hl1]
  have he := mul_le_mul_of_nonneg_right (mcut_decay (m := m) hl0 hl1 ht ht1)
    (pow_nonneg hk (2 * mcut m lam theta))
  rw [rho_pow_identity hl1] at he
  exact he.trans_eq (by unfold delta; ring)

theorem input_error_bound {C ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ epsilon m lam C theta) (hC : 0 ≤ C) : C * ε ≤ delta m lam theta := by
  have he := hε.trans (min_le_right _ _)
  have hm := (le_div_iff₀ (by linarith : 0 < C + 1)).mp he
  nlinarith

/-- Combine the input-error and high-spectral decay bounds into the
low-energy filtering budget. -/
theorem filtering_budget (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1)
    {C ε : ℝ} (hC : 0 ≤ C) (hε0 : 0 ≤ ε) (hε : ε ≤ epsilon m lam C theta) :
    C * ε + (1 - lam)^(2 * mcut m lam theta) ≤
      kappa lam * (1 - kappa lam)^(2 * mcut m lam theta) * mu m lam theta := by
  have he := add_le_add (input_error_bound hε0 hε hC) (high_spectral_decay (m := m) hl0 hl1 ht ht1)
  exact he.trans_eq (by unfold delta; ring)

/-- Bound the filtered-energy remainder by half the squared tolerance. -/
theorem filtered_energy_budget (hl0 : 0 < lam) (hl1 : lam < 1) (ht : 0 < theta) (ht1 : theta < 1) :
    mu m lam theta + (1 - kappa lam)^(2 * L m lam theta) ≤ (beta m lam theta)^2 / 2 := by
  have hμ := mu_pos (m := m) hl0 ht ht1
  have hL : (1 : ℝ) ≤ L m lam theta := by exact_mod_cast L_pos (m := m) hl0 ht ht1
  have hLs : 1 ≤ (L m lam theta : ℝ)^2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hLs hμ.le
  have hbudget := mu_budget (m := m) hl0 ht ht1
  have hd := L_decay (m := m) hl0 hl1 ht ht1
  have hp : 0 ≤ (1 - kappa lam)^(L m lam theta) := by
    apply pow_nonneg
    linarith [kappa_lt_one hl1]
  have hb := beta_pos (m := m) hl0 ht ht1
  rw [mul_comm 2 (L m lam theta), pow_mul]
  nlinarith

end PolyCounterexample.FilteringParameters
