module

public import ThomGame.Analysis.MatrixALTOrthogonalFamily
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem three_mul_self_le_two_rpow {x : ℝ} (hx : 96 ≤ x) : 3 * x ≤ (2 : ℝ) ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have harg : 0 ≤ Real.log 2 * x := mul_nonneg (by linarith) hx0
  have hprod : x / 2 ≤ Real.log 2 * x := by
    have h := mul_le_mul_of_nonneg_right hlog hx0
    nlinarith
  have hs : (x / 2)^2 ≤ (Real.log 2 * x)^2 := pow_le_pow_left₀ (by positivity) hprod 2
  have he := Real.quadratic_le_exp_of_nonneg harg
  rw [Real.rpow_def_of_pos (by norm_num) x]
  nlinarith [mul_nonneg hx0 (show 0 ≤ x - 24 by linarith)]

theorem blueprint_block_t_eighth_le {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) : t^8 ≤ ((2 : ℝ)^568)⁻¹ := by
  calc
    t^8 ≤ (((2 : ℝ)^71)⁻¹)^8 := pow_le_pow_left₀ ht0.le ht71 8
    _ = ((2 : ℝ)^568)⁻¹ := by rw [inv_pow, ← pow_mul]

theorem blueprint_block_L_lower {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) : (2 : ℝ)^568 ≤ (t^8)⁻¹ := by
  simpa only [inv_inv] using
    (inv_le_inv₀ (by positivity) (by positivity)).2 (blueprint_block_t_eighth_le ht0 ht71)

theorem blueprint_block_gamma_le_t24 {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) : (2 : ℝ)^(-((t^8)⁻¹) : ℝ) ≤ t^24 := by
  let L := (t^8)⁻¹
  have hL : (2 : ℝ)^568 ≤ L := blueprint_block_L_lower ht0 ht71
  have hL0 : 0 < L := by positivity
  have hx : 96 ≤ L / 3 := by
    have h29 : (2 : ℝ)^9 ≤ (2 : ℝ)^568 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h29
    have h288 : (288 : ℝ) ≤ L := (show (288 : ℝ) ≤ 512 by norm_num).trans (h29.trans hL)
    linarith only [h288]
  have hthird : L ≤ (2 : ℝ)^(L / 3) := by
    have h := three_mul_self_le_two_rpow hx
    nlinarith
  have hpow : L^3 ≤ (2 : ℝ)^L := by
    calc
      L^3 ≤ ((2 : ℝ)^(L / 3))^3 := pow_le_pow_left₀ hL0.le hthird 3
      _ = (2 : ℝ)^L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hinv : ((2 : ℝ)^L)⁻¹ ≤ (L^3)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 hpow
  change (2 : ℝ)^(-L) ≤ t^24
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact hinv.trans_eq (by simp [L, ← inv_pow, ← pow_mul])

theorem blueprint_block_gamma_le_t_eighth {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) : (2 : ℝ)^(-((t^8)⁻¹) : ℝ) ≤ t^8 := by
  have ht1 : t ≤ 1 := ht71.trans (by norm_num)
  exact (blueprint_block_gamma_le_t24 ht0 ht71).trans
    (pow_le_pow_of_le_one ht0.le ht1 (by omega))

theorem blueprint_block_gamma_le_kappa_div_1024 {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) : (2 : ℝ)^(-((t^8)⁻¹) : ℝ) ≤ 1 / (192 * 1024) := by
  have hpow : (2 : ℝ)^18 ≤ (2 : ℝ)^568 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hi : ((2 : ℝ)^568)⁻¹ ≤ 1 / (192 * 1024) := by
    calc
      ((2 : ℝ)^568)⁻¹ ≤ ((2 : ℝ)^18)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 hpow
      _ ≤ 1 / (192 * 1024) := by norm_num
  exact (blueprint_block_gamma_le_t_eighth ht0 ht71).trans
    ((blueprint_block_t_eighth_le ht0 ht71).trans hi)

theorem blueprint_block_nine_gamma32_le_gamma16 {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) :
    9 * ((2 : ℝ)^(-((t^8)⁻¹) : ℝ))^32 ≤ ((2 : ℝ)^(-((t^8)⁻¹) : ℝ))^16 := by
  let γ := (2 : ℝ)^(-((t^8)⁻¹) : ℝ)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγsmall : γ ≤ 1 / (192 * 1024) := blueprint_block_gamma_le_kappa_div_1024 ht0 ht71
  have hγ16 : γ^16 ≤ 1 / 9 :=
    (pow_le_pow_left₀ hγ0.le hγsmall 16).trans (by norm_num)
  have hcoef : 9 * γ^16 ≤ 1 := by linarith only [hγ16]
  change 9 * γ^32 ≤ γ^16
  rw [show γ^32 = γ^16 * γ^16 by ring]
  nlinarith [mul_le_mul_of_nonneg_right hcoef (pow_nonneg hγ0.le 16)]

theorem blueprint_block_energy_rhs_le {t : ℝ} (ht0 : 0 < t)
    (ht71 : t ≤ ((2 : ℝ)^71)⁻¹) :
    let γ := (2 : ℝ)^(-((t^8)⁻¹) : ℝ)
    let L := (t^8)⁻¹
    2 * (2^8 * γ^2) + 8 * Real.exp (4 * (L / 16)) * Real.sqrt (2^8 * γ^2) / t^8 +
      64 * (L / 16)^(-(1 / 2 : ℝ)) ≤ 512 * t^4 := by
  dsimp only
  let γ := (2 : ℝ)^(-((t^8)⁻¹) : ℝ)
  let L := (t^8)⁻¹
  change 2 * (2^8 * γ^2) + 8 * Real.exp (4 * (L / 16)) * Real.sqrt (2^8 * γ^2) / t^8 +
    64 * (L / 16)^(-(1 / 2 : ℝ)) ≤ 512 * t^4
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ8 : γ ≤ t^8 := blueprint_block_gamma_le_t_eighth ht0 ht71
  have hγ24 : γ ≤ t^24 := blueprint_block_gamma_le_t24 ht0 ht71
  have hL0 : 0 < L := by dsimp [L]; positivity
  have ht8ne : t^8 ≠ 0 := (pow_pos ht0 8).ne'
  have ht_half : t ≤ 1 / 2 := ht71.trans (by norm_num)
  have hγsq : γ^2 ≤ t^16 := by
    have h := pow_le_pow_left₀ hγ0.le hγ8 2
    nlinarith
  have ht12 : t^12 ≤ 1 / 4 :=
    (pow_le_pow_left₀ ht0.le ht_half 12).trans (by norm_num)
  have ht16 : t^16 ≤ t^4 / 4 := by
    calc
      t^16 = t^4 * t^12 := by ring
      _ ≤ t^4 * (1 / 4) := mul_le_mul_of_nonneg_left ht12 (by positivity)
      _ = t^4 / 4 := by ring
  have hfirst : 2 * (2^8 * γ^2) ≤ 128 * t^4 := by nlinarith
  have hsqrt : Real.sqrt (2^8 * γ^2) = 16 * γ := by
    rw [show (2 : ℝ)^8 * γ^2 = (16 * γ)^2 by ring, Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (4 * (L / 16)) ≤ (2 : ℝ)^(L / 2) := by
    calc
      Real.exp (4 * (L / 16)) = (Real.exp 1)^(L / 4) := by
        rw [Real.exp_one_rpow]
        congr 1
        ring
      _ ≤ (4 : ℝ)^(L / 4) := Real.rpow_le_rpow (Real.exp_nonneg _)
        (Real.exp_one_lt_three.le.trans (by norm_num)) (by positivity)
      _ = (2 : ℝ)^(L / 2) := by
        rw [show (4 : ℝ) = 2^2 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hdyadic : (2 : ℝ)^(L / 2) * γ = Real.sqrt γ := by
    calc
      (2 : ℝ)^(L / 2) * γ = (2 : ℝ)^(L / 2 + -L) := by rw [Real.rpow_add (by norm_num)]
      _ = (2 : ℝ)^((-L) * (1 / 2 : ℝ)) := by congr 1; ring
      _ = ((2 : ℝ)^(-L))^(1 / 2 : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ = Real.sqrt γ := by rw [← Real.sqrt_eq_rpow]
  have hsqrtγ : Real.sqrt γ ≤ t^12 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    convert hγ24 using 1
    ring
  have hLsqrt : L * Real.sqrt γ ≤ t^4 := by
    calc
      L * Real.sqrt γ ≤ L * t^12 := mul_le_mul_of_nonneg_left hsqrtγ hL0.le
      _ = t^4 := by dsimp [L]; field_simp [ht8ne]
  have hmiddle : 8 * Real.exp (4 * (L / 16)) * Real.sqrt (2^8 * γ^2) / t^8 ≤
      128 * t^4 := by
    rw [hsqrt]
    calc
      8 * Real.exp (4 * (L / 16)) * (16 * γ) / t^8 =
          128 * L * (Real.exp (4 * (L / 16)) * γ) := by
        dsimp [L]
        field_simp [ht8ne]
        norm_num
      _ ≤ 128 * L * ((2 : ℝ)^(L / 2) * γ) := by gcongr
      _ = 128 * (L * Real.sqrt γ) := by rw [hdyadic]; ring
      _ ≤ 128 * t^4 := mul_le_mul_of_nonneg_left hLsqrt (by norm_num)
  have htime : (L / 16)^(-(1 / 2 : ℝ)) = 4 * t^4 := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt (L / 16) = (4 * t^4)⁻¹ := by
      rw [show L / 16 = ((4 * t^4)⁻¹)^2 by dsimp [L]; field_simp [ht8ne]; norm_num,
        Real.sqrt_sq (by positivity)]
    rw [hs, inv_inv]
  have hthird : 64 * (L / 16)^(-(1 / 2 : ℝ)) ≤ 256 * t^4 := by
    calc
      64 * (L / 16)^(-(1 / 2 : ℝ)) = 256 * t^4 := by rw [htime]; ring
      _ ≤ 256 * t^4 := le_rfl
  linarith

/-- Construct the orthogonal partial-isometry family with the explicit
blueprint energy and coverage budgets. -/
theorem exists_blueprint_block_orthogonal_family {μ : Type*} [Fintype μ] [DecidableEq μ]
    {d h : ℕ} [NeZero d] [NeZero h] {q : μ → CMatrix d}
    (hq : ∀ i, IsStarProjection (q i)) (U : Fin h → UnitaryMatrix d)
    {t : ℝ} (ht0 : 0 < t) (ht71 : t ≤ ((2 : ℝ)^71)⁻¹)
    (htrace : ∑ i, matrixTraceReal d (q i) ≤ 3)
    (henergy : ∑ i, matrixCoordinateEnergy U (q i) ≤
      2^8 * ((2 : ℝ)^(-((t^8)⁻¹) : ℝ))^2) :
    ∃ V : μ → CMatrix d,
      (∀ i, IsStarProjection ((V i)ᴴ * V i)) ∧
      (∀ i, IsStarProjection (V i * (V i)ᴴ)) ∧
      (∀ i, V i * (V i)ᴴ ≤ q i) ∧
      Pairwise (fun i j => ((V i)ᴴ * V i) * ((V j)ᴴ * V j) = 0) ∧
      (∑ i, matrixCoordinateEnergy U (V i)) ≤ 512 * t^4 ∧
      (∑ i, matrixCoordinateEnergy U ((V i)ᴴ * V i)) ≤
        4 * ∑ i, matrixCoordinateEnergy U (V i) ∧
      matrixFamilyCoverageDefect (fun i => (V i)ᴴ * V i) - matrixFamilyCoverageDefect q ≤
        4 * t^8 := by
  let γ := (2 : ℝ)^(-((t^8)⁻¹) : ℝ)
  let L := (t^8)⁻¹
  change ∑ i, matrixCoordinateEnergy U (q i) ≤ 2^8 * γ^2 at henergy
  have hL : (2 : ℝ)^568 ≤ L := blueprint_block_L_lower ht0 ht71
  have hL16 : 16 ≤ L := by
    have h24 : (2 : ℝ)^4 ≤ (2 : ℝ)^568 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h24
    exact h24.trans hL
  obtain ⟨V, hVi, hVf, hVq, horth, hVe, hPe, hcov⟩ :=
    exists_matrixOrthogonalFamily_ALT_3_14 (a := t^8) (t := L / 16) hq U htrace henergy
      (pow_pos ht0 8) ((le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2 (by simpa using hL16))
  refine ⟨V, hVi, hVf, hVq, horth, hVe.trans ?_, hPe, hcov⟩
  simpa [γ, L] using blueprint_block_energy_rhs_le ht0 ht71

end PolyCounterexample.Spectral
