module

public import PolyCounterexample.Proof.Spectral.FiniteConvolutionRoot
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The coefficient of a product in the finite group algebra. -/
def coefficientProduct (a b : G → ℂ) (g : G) : ℂ := ∑ h, a h * b (h⁻¹ * g)

/-- The involution on finite group-algebra coefficients. -/
def coefficientStar (a : G → ℂ) (g : G) : ℂ := star (a g⁻¹)

theorem convolution_apply (a : G → ℂ) (v : Space G) (g : G) :
    convolution a v g = ∑ h, a h * v (h⁻¹ * g) := by
  simp [convolution]

theorem convolution_injective : Function.Injective (convolution (G := G)) := by
  intro a b hab
  have h := congrArg (fun T : Space G →L[ℂ] Space G => T (delta 1)) hab
  rw [convolution_delta_one, convolution_delta_one] at h
  exact congrArg WithLp.ofLp h

/-- Convolution intertwines coefficient products and operator composition. -/
theorem convolution_product (a b : G → ℂ) :
    convolution a * convolution b = convolution (coefficientProduct a b) := by
  calc
    _ = convolution (fun g => (convolution a * convolution b) (delta 1) g) :=
      commuting_right_eq_convolution _ (fun g =>
        (convolution_commutes_right a g).mul_left (convolution_commutes_right b g))
    _ = _ := by
      congr 1
      funext g
      simp only [mul_apply_eq_comp, convolution_delta_one, convolution_apply,
        coefficientProduct, WithLp.ofLp_toLp]

theorem leftOperator_star (g : G) : star (leftOperator g) = leftOperator g⁻¹ := by
  have h := (left g).star_eq_symm
  change star (leftOperator g) = (left g).symm.toLinearIsometry.toContinuousLinearMap at h
  rw [h]
  have hi : (left g).symm = left g⁻¹ := by
    change (representation g)⁻¹ = representation g⁻¹
    exact (map_inv representation g).symm
  rw [hi]
  rfl

/-- Convolution intertwines the coefficient involution and operator adjoint. -/
theorem convolution_star (a : G → ℂ) : star (convolution a) = convolution (coefficientStar a) := by
  rw [convolution]
  change ContinuousLinearMap.adjoint (∑ g, a g • leftOperator g) = _
  rw [map_sum]
  change (∑ g, star (a g • leftOperator g)) = _
  simp only [star_smul, leftOperator_star, convolution, coefficientStar]
  have h := Equiv.sum_comp (Equiv.inv G) (fun g => star (a g⁻¹) • leftOperator g)
  simpa only [Equiv.inv_apply, inv_inv] using h

theorem convolution_add (a b : G → ℂ) : convolution (a + b) = convolution a + convolution b := by
  ext v g
  simp [convolution_apply, add_mul, Finset.sum_add_distrib]

theorem convolution_sub (a b : G → ℂ) : convolution (a - b) = convolution a - convolution b := by
  ext v g
  simp [convolution_apply, sub_mul, Finset.sum_sub_distrib]

theorem convolution_smul (c : ℂ) (a : G → ℂ) : convolution (c • a) = c • convolution a := by
  simp [convolution, smul_smul, Finset.smul_sum]

end PolyCounterexample.FiniteRegular
