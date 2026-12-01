module

public import PolyCounterexample.Proof.Spectral.OrthogonalizationParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FilteringParameters

variable {m : ℕ} [NeZero m] {lam theta : ℝ}

theorem Kb_b_budget (hl : 0 < lam) : Kb m lam * b m lam theta = (r lam theta)^2 / 8 := by
  have h := Kb_pos (m := m) hl
  unfold b
  field_simp

theorem Kgamma_gamma_budget (hl : 0 < lam) :
    Kgamma m lam * gamma m lam theta ≤ (r lam theta)^2 / 8 := by
  have hk := Kgamma_pos (m := m) hl
  have hg : gamma m lam theta ≤ (r lam theta)^2 / (8 * Kgamma m lam) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm := (le_div_iff₀ (by positivity : 0 < 8 * Kgamma m lam)).mp hg
  nlinarith

theorem v_le_one : v m lam theta ≤ 1 := (min_le_left _ _).trans (by norm_num)

theorem alpha_le_v (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    alpha m lam theta ≤ v m lam theta := by
  have hv0 := v_pos (m := m) hl ht ht1
  have hv1 := v_le_one (m := m) (lam := lam) (theta := theta)
  unfold alpha
  nlinarith

theorem alpha_edit_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    16 * (m : ℝ) * alpha m lam theta ≤ (r lam theta)^2 / 8 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hv : v m lam theta ≤ (r lam theta)^2 / (128 * m) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * m)).mp hv
  have ha := mul_le_mul_of_nonneg_left (alpha_le_v (m := m) hl ht ht1)
    (show (0 : ℝ) ≤ 16 * m by positivity)
  nlinarith

theorem sqrt_alpha (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    Real.sqrt (alpha m lam theta) = v m lam theta :=
  Real.sqrt_sq (v_pos (m := m) hl ht ht1).le

theorem coverage_edit_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    16 * (m : ℝ) * C0 lam * Real.sqrt (alpha m lam theta) ≤ (r lam theta)^2 / 8 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc := C0_pos hl
  have hv : v m lam theta ≤ (r lam theta)^2 / (128 * m * C0 lam) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have he := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * m * C0 lam)).mp hv
  rw [sqrt_alpha hl ht ht1]
  nlinarith

theorem a_edit_budget : 64 * (m : ℝ) * a m lam theta ≤ (r lam theta)^2 / 8 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have ha : a m lam theta ≤ (r lam theta)^2 / (512 * m) := min_le_right _ _
  have he := (le_div_iff₀ (by positivity : (0 : ℝ) < 512 * m)).mp ha
  nlinarith

/-- Sum the five unitary-edit contributions into the final `5 * r^2 / 8` bound. -/
theorem total_edit_budget (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    Kb m lam * b m lam theta + Kgamma m lam * gamma m lam theta +
      16 * (m : ℝ) * alpha m lam theta +
      16 * (m : ℝ) * C0 lam * Real.sqrt (alpha m lam theta) +
      64 * (m : ℝ) * a m lam theta ≤ 5 * (r lam theta)^2 / 8 := by
  have h1 := Kb_b_budget (m := m) (theta := theta) hl
  have h2 := Kgamma_gamma_budget (m := m) (theta := theta) hl
  have h3 := alpha_edit_budget (m := m) hl ht ht1
  have h4 := coverage_edit_budget (m := m) hl ht ht1
  have h5 := a_edit_budget (m := m) (lam := lam) (theta := theta)
  linarith

theorem r_le_theta (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) : r lam theta ≤ theta := by
  have hn : (1 : ℝ) ≤ N lam theta := by exact_mod_cast N_pos hl ht ht1
  unfold r
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * N lam theta)).mpr
  nlinarith

theorem N_mul_r (hl : 0 < lam) (ht : 0 < theta) (ht1 : theta < 1) :
    (N lam theta : ℝ) * r lam theta = theta / 16 := by
  have hn : (0 : ℝ) < N lam theta := by exact_mod_cast N_pos hl ht ht1
  unfold r
  field_simp

end PolyCounterexample.FilteringParameters
