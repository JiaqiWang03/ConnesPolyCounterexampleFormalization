module

public import PolyCounterexample.Spec.SectionFour
import PolyCounterexample.Proof.Spectral.FilteringDecay
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open Blueprint

set_option exponentiation.threshold 20000
set_option maxRecDepth 10000

private theorem block_decay (q k : ℕ) (hq : 1 ≤ q) :
    (1 - (q : ℝ)⁻¹) ^ (q * k) ≤ ((2 : ℝ)^k)⁻¹ := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos : (0 : ℝ) < q := by linarith
  have hle : (q : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hq'
  have hh := Spectral.Filtering.reciprocal_decay (q : ℝ)⁻¹ (by positivity) hle q
  rw [mul_inv_cancel₀ hpos.ne'] at hh
  have hhalf : (1 - (q : ℝ)⁻¹)^q ≤ (2 : ℝ)⁻¹ := by linarith
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hhalf _

/-- The fixed spectral and near-inclusion errors satisfy the central-filter budget
in the proof of Theorem 4.8. The long Markov powers are compared in blocks. -/
theorem normalization_mixing_ledger :
    let k := ((2 : ℝ)^9)⁻¹
    let r := ((2 : ℝ)^10000)⁻¹
    let η := ((2 : ℝ)^800)⁻¹
    let ζ := ((2 : ℝ)^60)⁻¹
    let n : ℕ := 2^18 * 20
    let β := mixingBeta k r n
    let ε := mixingError k r n n
    let b := 2 * ε + 3 * (n : ℝ) * η
    β ≤ ((2 : ℝ)^4980)⁻¹ ∧ ε ≤ ((2 : ℝ)^2400)⁻¹ ∧
      b ≤ ((2 : ℝ)^774)⁻¹ ∧ (n : ℝ) * β + b ≤ ζ^12 / 2^42 ∧ b ≤ ζ := by
  dsimp only
  let k := ((2 : ℝ)^9)⁻¹
  let r := ((2 : ℝ)^10000)⁻¹
  let n := (2^18 * 20 : ℕ)
  let β := mixingBeta k r n
  let ε := mixingError k r n n
  have decay₁ : (1-k)^n ≤ ((2 : ℝ)^10240)⁻¹ := by
    have he : k = (512 : ℝ)⁻¹ := by norm_num [k]
    rw [he]
    exact block_decay 512 10240 (by decide)
  have decay₂ : (1-k/2)^n ≤ ((2 : ℝ)^5120)⁻¹ := by
    have he : k / 2 = (1024 : ℝ)⁻¹ := by norm_num [k]
    rw [he]
    exact block_decay 1024 5120 (by decide)
  have hβ : β ≤ ((2 : ℝ)^4980)⁻¹ := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ ((2 : ℝ)^10240)⁻¹ + r / k := add_le_add_left decay₁ _
      _ ≤ _ := by norm_num [r, k]
  have h₁ : Real.sqrt ((1-k/2)^n) ≤ ((2 : ℝ)^2560)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).mpr (decay₂.trans (by norm_num))
  have h₂ : Real.sqrt ((2 * (n : ℝ) * r + 4 * β) / k) ≤ ((2 : ℝ)^2474)⁻¹ := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    calc
      _ ≤ (2 * (n : ℝ) * r + 4 * ((2 : ℝ)^4980)⁻¹) / k := by gcongr
      _ ≤ _ := by norm_num [n, r, k]
  have h₃ : Real.sqrt β ≤ ((2 : ℝ)^2490)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).mpr (hβ.trans (by norm_num))
  have hε : ε ≤ ((2 : ℝ)^2400)⁻¹ := by
    calc
      _ ≤ ((2 : ℝ)^2560)⁻¹ + ((2 : ℝ)^2474)⁻¹ + n * ((2 : ℝ)^2490)⁻¹ :=
        add_le_add (add_le_add h₁ h₂) (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
      _ ≤ _ := by norm_num [n]
  refine ⟨hβ, hε, ?_⟩
  have hb : 2 * ε + 3 * (n : ℝ) * ((2 : ℝ)^800)⁻¹ ≤ ((2 : ℝ)^774)⁻¹ := by
    calc
      _ ≤ 2 * ((2 : ℝ)^2400)⁻¹ + 3 * (n : ℝ) * ((2 : ℝ)^800)⁻¹ := by gcongr
      _ ≤ _ := by norm_num [n]
  refine ⟨hb, ?_, hb.trans (by norm_num)⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg n)) hb).trans
    (by norm_num [n])

/-- Numerical budgets for commutant rounding, the median displacement and the final
reverse near inclusion at precision twenty. -/
theorem normalization_reverse_ledger (m : ℕ) (hm : m ≤ 512) :
    let k := ((2 : ℝ)^9)⁻¹
    let r := ((2 : ℝ)^10000)⁻¹
    let η := ((2 : ℝ)^800)⁻¹
    let ζ := ((2 : ℝ)^60)⁻¹
    let n : ℕ := 2^18 * 20
    let β := mixingBeta k r n
    let ν := 32 * ζ
    4 * ζ + 2 * Real.sqrt m * β ≤ 5 * ζ ∧ η + 16 * ζ ≤ ν ∧
      Real.sqrt 2 * ν + 16 * ζ ≤ 128 * ζ ∧
      Real.sqrt (2 * (2^12 * ζ^2) / k + 2 * n * r / k) + 2 * ζ ≤ 2^12 * ζ ∧
      2 * Real.sqrt (ν^2 + 8 * (2^12 * ζ)) + 16 * ζ ≤ ((2 : ℝ)^20)⁻¹ := by
  dsimp only
  have hβ := normalization_mixing_ledger.1
  have hs : Real.sqrt m ≤ 23 := (Real.sqrt_le_left (by norm_num)).mpr (by
    exact (Nat.cast_le.mpr hm).trans (by norm_num))
  have h₂ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  refine ⟨?_, by norm_num, ?_, ?_, ?_⟩
  · calc
      _ ≤ 4 * ((2 : ℝ)^60)⁻¹ + 2 * 23 * ((2 : ℝ)^4980)⁻¹ := by
        gcongr
        exact Real.sqrt_nonneg _
      _ ≤ _ := by norm_num
  · calc
      _ ≤ 2 * (32 * ((2 : ℝ)^60)⁻¹) + 16 * ((2 : ℝ)^60)⁻¹ := by gcongr
      _ ≤ _ := by norm_num
  · rw [← le_sub_iff_add_le, Real.sqrt_le_left (by norm_num)]
    norm_num
  · rw [← le_sub_iff_add_le, ← le_div_iff₀' (by norm_num : (0 : ℝ) < 2),
      Real.sqrt_le_left (by norm_num)]
    norm_num

end PolyCounterexample.Normalization
