module

public import PolyCounterexample.Proof.Normalization.MedianPartitionEstimate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

open scoped BigOperators
variable {n : ℕ} (μ : FiniteProbability n)

theorem normSq_real_imag (f : Fin n → ℂ) :
    μ.normSq f = μ.normSq (fun i => (f i).re) + μ.normSq (fun i => (f i).im) := by
  simp only [normSq, ← Finset.sum_add_distrib, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem pairing_re_symm (f g : Fin n → ℂ) : (μ.pairing f g).re = (μ.pairing g f).re := by
  simp only [← μ.embedding_pairing, ← RCLike.re_to_complex, inner_re_symm]

end PolyCounterexample.FiniteProbability

namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem action_realPart (f : Fin n → ℂ) :
    P.action (fun i => (f i).re) = fun i => ((P.action f i).re : ℂ) := by
  ext i
  simp only [action_apply, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_sum, Complex.ofReal_mul]

theorem action_imagPart (f : Fin n → ℂ) :
    P.action (fun i => (f i).im) = fun i => ((P.action f i).im : ℂ) := by
  ext i
  simp only [action_apply, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_sum, Complex.ofReal_mul]

theorem energy_realPart_le (f : Fin n → ℂ) : P.energy (fun i => (f i).re) ≤ P.energy f := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (P.edgeWeight_nonneg i j)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)

theorem energy_imagPart_le (f : Fin n → ℂ) : P.energy (fun i => (f i).im) ≤ P.energy f := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (P.edgeWeight_nonneg i j)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_im_le_norm _)

theorem energy_action_le_uniform_defect {δ : ℝ} (hδ : 0 ≤ δ)
    (hdefect : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (P.action f - P.action (P.action f)) ≤ δ)
    (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : P.energy (P.action f) ≤ δ := by
  have hb := P.energy_action_le_defect f
  have hn := μ.norm_le_one f hf
  have hd := hdefect f hf
  have hm := mul_le_mul hn hd (μ.norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  simpa only [one_mul] using hb.trans hm

/-- Bound the residual from partition averaging by the uniform Markov defect and boundary mass. -/
theorem partition_smoothing_norm (π : FiniteAtomPartition n) (B : Finset (Fin n))
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbudget : δ ≤ ρ^3 / 64)
    (hB : μ.setMass B ≤ ρ^2) (hbound : (∑ C ∈ π.blocks, P.boundary C) ≤ 6 * ρ)
    (hexp : ∀ C ∈ π.blocks, C ≠ B → P.halfSetExpansion C)
    (hdefect : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (P.action f - P.action (P.action f)) ≤ δ)
    (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    μ.norm (P.action f - μ.partitionAverage π.setoid (P.action f)) ≤ 44 * Real.sqrt ρ := by
  have he := P.energy_action_le_uniform_defect hδ hdefect f hf
  have hrho : ρ^2 ≤ ρ := by nlinarith
  have hrho3 : ρ^3 ≤ ρ^2 := by nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hρ₁)]
  have hsqrt : Real.sqrt (δ/2) ≤ ρ/8 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  have hreal := P.partition_real_residual_normSq π B hexp (fun i => (P.action f i).re)
    (fun i => (Complex.abs_re_le_norm _).trans (P.preserves_contractions f hf i))
  have himag := P.partition_real_residual_normSq π B hexp (fun i => (P.action f i).im)
    (fun i => (Complex.abs_im_le_norm _).trans (P.preserves_contractions f hf i))
  have her := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ((P.energy_realPart_le _).trans he) (by norm_num : (0:ℝ) ≤ 2))
  have hei := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ((P.energy_imagPart_le _).trans he) (by norm_num : (0:ℝ) ≤ 2))
  have hsum : μ.normSq (P.action f - μ.partitionAverage π.setoid (P.action f)) ≤ 1750 * ρ := by
    rw [μ.normSq_real_imag]
    have hEre := (μ.partitionMarkov π.setoid).action_realPart (P.action f)
    have hEim := (μ.partitionMarkov π.setoid).action_imagPart (P.action f)
    simp only [μ.partitionMarkov_action] at hEre hEim
    have hre : (fun i => (((P.action f - μ.partitionAverage π.setoid (P.action f)) i).re : ℂ)) =
        (fun i => ((P.action f i).re : ℂ)) - μ.partitionAverage π.setoid (fun i => (P.action f i).re) := by
      rw [hEre]
      ext i
      simp [Complex.ofReal_sub]
    have him : (fun i => (((P.action f - μ.partitionAverage π.setoid (P.action f)) i).im : ℂ)) =
        (fun i => ((P.action f i).im : ℂ)) - μ.partitionAverage π.setoid (fun i => (P.action f i).im) := by
      rw [hEim]
      ext i
      simp [Complex.ofReal_sub]
    rw [hre, him]
    nlinarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hs := Real.sq_sqrt hρ.le
  nlinarith

end PolyCounterexample.FiniteReversibleMarkov
