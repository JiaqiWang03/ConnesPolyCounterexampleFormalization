module

public import PolyCounterexample.Proof.Spectral.FiniteConvolutionAlgebra
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Extend a family of operators linearly to finitely supported group coefficients. -/
def linearExtension (φ : G → H →L[ℂ] H) (a : G → ℂ) : H →L[ℂ] H := ∑ g, a g • φ g

/-- Expand the linear extension of a convolution product as a double sum. -/
theorem linearExtension_product_formula (φ : G → H →L[ℂ] H) (a b : G → ℂ) :
    linearExtension φ (coefficientProduct a b) = ∑ g, ∑ h, (a g * b h) • φ (g * h) := by
  simp only [linearExtension, coefficientProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  have h := Equiv.sum_comp (Equiv.mulLeft g) (fun k => (a g * b (g⁻¹ * k)) • φ k)
  change (∑ k, (a g * b (g⁻¹ * (g * k))) • φ (g * k)) =
    ∑ k, (a g * b (g⁻¹ * k)) • φ k at h
  simpa only [inv_mul_cancel_left] using h.symm

/-- Bound the failure of a linear extension to preserve products by the
coefficient norms times a uniform pairwise product error. -/
theorem linearExtension_product_error (φ : G → H →L[ℂ] H) (a b : G → ℂ) (x : H) (η : ℝ)
    (herr : ∀ g h, ‖(φ g * φ h - φ (g * h)) x‖ ≤ η) :
    ‖(linearExtension φ a * linearExtension φ b - linearExtension φ (coefficientProduct a b)) x‖ ≤
      (∑ g, ‖a g‖) * (∑ h, ‖b h‖) * η := by
  have he : (linearExtension φ a * linearExtension φ b - linearExtension φ (coefficientProduct a b)) x =
      ∑ g, ∑ h, (a g * b h) • ((φ g * φ h - φ (g * h)) x) := by
    rw [linearExtension_product_formula]
    simp only [linearExtension, sub_apply, mul_apply_eq_comp, sum_apply, smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_sub, smul_smul, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [he]
  calc
    _ ≤ ∑ g, ‖∑ h, (a g * b h) • ((φ g * φ h - φ (g * h)) x)‖ := norm_sum_le _ _
    _ ≤ ∑ g, ∑ h, ‖(a g * b h) • ((φ g * φ h - φ (g * h)) x)‖ :=
      Finset.sum_le_sum (fun g _ => norm_sum_le _ _)
    _ ≤ ∑ g, ∑ h, (‖a g‖ * ‖b h‖) * η := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro h _
      rw [norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (herr g h) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum]

end PolyCounterexample.FiniteRegular
