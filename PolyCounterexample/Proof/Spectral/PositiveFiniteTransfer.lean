module

public import PolyCounterexample.Proof.Spectral.ApproximateFiniteTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

variable {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem coefficientStar_norm_sum (a : G → ℂ) : (∑ g, ‖coefficientStar a g‖) = ∑ g, ‖a g‖ := by
  simp only [coefficientStar, norm_star]
  exact Equiv.sum_comp (Equiv.inv G) (fun g => ‖a g‖)

theorem linearExtension_star (φ : G → H →L[ℂ] H)
    (hstar : ∀ g, φ g⁻¹ = star (φ g)) (a : G → ℂ) :
    linearExtension φ (coefficientStar a) = star (linearExtension φ a) := by
  rw [linearExtension]
  change _ = ContinuousLinearMap.adjoint (∑ g, a g • φ g)
  rw [map_sum]
  change _ = ∑ g, star (a g • φ g)
  simp only [coefficientStar, star_smul, ← hstar]
  have h := Equiv.sum_comp (Equiv.inv G) (fun g => star (a g⁻¹) • φ g)
  simpa only [Equiv.inv_apply, inv_inv] using h.symm

/-- Transfer a group-algebra square to a positive quadratic-form lower
bound for an approximately multiplicative operator family. -/
theorem positive_square_transfer (φ : G → H →L[ℂ] H)
    (hstar : ∀ g, φ g⁻¹ = star (φ g)) (a : G → ℂ) (x : H) (hx : ‖x‖ ≤ 1)
    (η : ℝ) (herr : ∀ g h, ‖(φ g * φ h - φ (g * h)) x‖ ≤ η) :
    -(∑ g, ‖a g‖) ^ 2 * η ≤
      (inner ℂ x (linearExtension φ (coefficientProduct (coefficientStar a) a) x)).re := by
  let A := linearExtension φ a
  let B := linearExtension φ (coefficientProduct (coefficientStar a) a)
  have he := linearExtension_product_error φ (coefficientStar a) a x η herr
  rw [coefficientStar_norm_sum, linearExtension_star φ hstar] at he
  change ‖(star A * A - B) x‖ ≤ (∑ g, ‖a g‖) * (∑ g, ‖a g‖) * η at he
  have hinner : |(inner ℂ x ((star A * A - B) x)).re| ≤ ‖(star A * A - B) x‖ := by
    calc
      _ ≤ ‖inner ℂ x ((star A * A - B) x)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖(star A * A - B) x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * ‖(star A * A - B) x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = _ := one_mul _
  have hn : (inner ℂ x ((star A * A) x)).re = ‖A x‖ ^ 2 := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hupper := (abs_le.mp (hinner.trans he)).2
  rw [sub_apply, inner_sub_right, Complex.sub_re, hn] at hupper
  have hs := sq_nonneg ‖A x‖
  change -(∑ g, ‖a g‖) ^ 2 * η ≤ (inner ℂ x (B x)).re
  nlinarith

end PolyCounterexample.FiniteRegular
