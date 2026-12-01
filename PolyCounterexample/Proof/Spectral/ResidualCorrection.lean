module

public import PolyCounterexample.Proof.Spectral.WordEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open IntegerRelations ThomGame.Word
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Express the real isometry pairing in terms of its displacement. -/
theorem isometry_inner_real (U : H ≃ₗᵢ[ℂ] H) (y : H) :
    (inner ℂ y (U y)).re = ‖y‖ ^ 2 - ‖U y - y‖ ^ 2 / 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) y (U y)
  rw [U.norm_map, norm_sub_rev y (U y)] at h
  change ‖U y - y‖ ^ 2 = ‖y‖ ^ 2 - 2 * (inner ℂ y (U y)).re + ‖y‖ ^ 2 at h
  linarith

/-- The radius-four residual estimate: this supplies the exact factor eight
used when converting the rational Gram candidate to a positive spectral gap. -/
theorem residual_radius_four {ι : Type*} [Fintype ι]
    (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (words : ι → SignedWord) (coeff : ι → ℝ)
    (hlength : ∀ i, (words i).length ≤ 4) (hzero : ∑ i, coeff i = 0) :
    -8 * (∑ i, |coeff i|) * generatorEnergy U y ≤
      ∑ i, coeff i * (inner ℂ y (eval U (words i) y)).re := by
  have hE := generatorEnergy_nonneg U y
  have hword (i : ι) : ‖eval U (words i) y - y‖ ^ 2 ≤ 16 * generatorEnergy U y := by
    have hlen : ((words i).length : ℝ) ≤ 4 := by exact_mod_cast hlength i
    have hlen0 : (0 : ℝ) ≤ (words i).length := Nat.cast_nonneg _
    exact (word_energy_le U y (words i)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith : ((words i).length : ℝ) ^ 2 ≤ 16) hE)
  have hterm (i : ι) : coeff i * ‖eval U (words i) y - y‖ ^ 2 ≤
      |coeff i| * (16 * generatorEnergy U y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self (coeff i)) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hword i) (abs_nonneg _))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  rw [← Finset.sum_mul] at hsum
  have heq : (∑ i, coeff i * (inner ℂ y (eval U (words i) y)).re) =
      -(∑ i, coeff i * ‖eval U (words i) y - y‖ ^ 2) / 2 := by
    simp_rw [isometry_inner_real, mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul,
      ← Finset.sum_div, zero_sub, neg_div]
  rw [heq]
  linarith

end PolyCounterexample.Spectral
