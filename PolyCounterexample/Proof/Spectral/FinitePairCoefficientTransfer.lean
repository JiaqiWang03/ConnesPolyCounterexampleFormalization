module

public import PolyCounterexample.Proof.Spectral.FiniteSubgroupCoefficients
public import PolyCounterexample.Proof.Spectral.FinitePairRoot
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair

open GroupData FiniteRegular ThomGame.Analysis
open scoped BigOperators

/-- The group-algebra coefficients representing the pair Laplacian. -/
def pairCoefficient (r : ℕ) : GroupData r → ℂ :=
  (2 : ℂ) • unitCoefficient - subgroupCoefficient (scalarSubgroup r) -
    subgroupCoefficient (vectorSubgroup r)

theorem pairCoefficient_norm_sum (r : ℕ) : (∑ g, ‖pairCoefficient r g‖) ≤ 4 := by
  calc
    _ ≤ ∑ g : GroupData r, (2 * ‖unitCoefficient g‖ +
        ‖subgroupCoefficient (scalarSubgroup r) g‖ + ‖subgroupCoefficient (vectorSubgroup r) g‖) := by
      apply Finset.sum_le_sum
      intro g _
      dsimp [pairCoefficient]
      have ht := norm_sub_le ((2 : ℂ) • unitCoefficient g - subgroupCoefficient (scalarSubgroup r) g)
        (subgroupCoefficient (vectorSubgroup r) g)
      have hu := norm_sub_le ((2 : ℂ) • unitCoefficient g) (subgroupCoefficient (scalarSubgroup r) g)
      norm_num [smul_eq_mul] at hu ht
      linarith
    _ = 4 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        unitCoefficient_norm_sum, subgroupCoefficient_norm_sum, subgroupCoefficient_norm_sum]
      norm_num

theorem convolution_pairCoefficient (r : ℕ) :
    convolution (pairCoefficient r) = pairLaplacian (representation (G := GroupData r)) := by
  rw [pairCoefficient, convolution_sub, convolution_sub, convolution_smul,
    convolution_unit, convolution_subgroup, convolution_subgroup]
  simp only [pairLaplacian, scalarAverage, vectorAverage]
  module

/-- The coefficients of the positive residual pair polynomial. -/
def positivePairCoefficient (r : ℕ) : GroupData r → ℂ :=
  coefficientProduct (pairCoefficient r) (pairCoefficient r) - (17 / 32 : ℂ) • pairCoefficient r

theorem convolution_positivePairCoefficient (r : ℕ) :
    convolution (positivePairCoefficient r) =
      pairPositivePolynomial (representation (G := GroupData r)) := by
  rw [positivePairCoefficient, convolution_sub, convolution_smul,
    ← convolution_product, convolution_pairCoefficient]
  unfold pairPositivePolynomial
  congr 1
  have he : (17 / 32 : ℂ) = ((17 / 32 : ℝ) : ℂ) := by norm_num
  rw [he]
  apply ContinuousLinearMap.ext
  intro x
  simp only [smul_apply, Complex.coe_smul]

theorem positivePairCoefficient_square (r : ℕ) :
    ∃ a : GroupData r → ℂ,
      coefficientProduct (coefficientStar a) a = positivePairCoefficient r ∧
      (∑ g, ‖a g‖)^2 ≤ 3 * (5 * (5^r * 5^r) : ℕ) := by
  obtain ⟨a, ha, hn⟩ := finite_pair_coefficient_certificate r
  refine ⟨a, ?_, hn⟩
  apply convolution_injective
  rw [← convolution_product, ← convolution_star, convolution_positivePairCoefficient]
  exact ha

variable {r : ℕ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The pair Laplacian formed from an approximate operator-valued action. -/
def transferredPairLaplacian (φ : GroupData r → H →L[ℂ] H) : H →L[ℂ] H :=
  (1 - subgroupLinearAverage φ (scalarSubgroup r)) +
    (1 - subgroupLinearAverage φ (vectorSubgroup r))

theorem linearExtension_pairCoefficient (φ : GroupData r → H →L[ℂ] H) (h1 : φ 1 = 1) :
    linearExtension φ (pairCoefficient r) = transferredPairLaplacian φ := by
  rw [pairCoefficient, linearExtension_sub, linearExtension_sub, linearExtension_smul,
    linearExtension_unit, linearExtension_subgroup, linearExtension_subgroup, h1]
  simp only [transferredPairLaplacian, two_smul ℂ]
  abel

/-- The finite square-root certificate transferred to an approximate action.
Its hypotheses will be supplied by the concrete matrix normal-word map. -/
theorem pair_quadratic_transfer (φ : GroupData r → H →L[ℂ] H)
    (h1 : φ 1 = 1) (hstar : ∀ g, φ g⁻¹ = star (φ g))
    (x : H) (hx : ‖x‖ ≤ 1) (η : ℝ) (hη : 0 ≤ η)
    (herr : ∀ g h, ‖(φ g * φ h - φ (g * h)) x‖ ≤ η) :
    -((16 : ℝ) + 3 * (5 * (5^r * 5^r) : ℕ)) * η ≤
      (inner ℂ x ((transferredPairLaplacian φ * transferredPairLaplacian φ -
        (17 / 32 : ℝ) • transferredPairLaplacian φ) x)).re := by
  obtain ⟨a, ha, hn⟩ := positivePairCoefficient_square r
  have hp := positive_square_transfer φ hstar a x hx η herr
  rw [ha] at hp
  have hbound : -(3 * (5 * (5^r * 5^r) : ℕ) : ℝ) * η ≤
      (inner ℂ x (linearExtension φ (positivePairCoefficient r) x)).re := by
    have hmul := mul_le_mul_of_nonneg_right hn hη
    linarith
  have he := linearExtension_product_error φ (pairCoefficient r) (pairCoefficient r) x η herr
  have hl1 : 0 ≤ ∑ g, ‖pairCoefficient r g‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hl4 := pairCoefficient_norm_sum r
  have hl16 : (∑ g, ‖pairCoefficient r g‖) * (∑ g, ‖pairCoefficient r g‖) ≤ 16 := by nlinarith
  have he16 := he.trans (mul_le_mul_of_nonneg_right hl16 hη)
  rw [linearExtension_pairCoefficient φ h1] at he16
  let D := transferredPairLaplacian φ
  let R := linearExtension φ (positivePairCoefficient r)
  have hR : R = linearExtension φ (coefficientProduct (pairCoefficient r) (pairCoefficient r)) -
      (17 / 32 : ℝ) • D := by
    dsimp only [R, positivePairCoefficient]
    rw [linearExtension_sub, linearExtension_smul, linearExtension_pairCoefficient φ h1]
    have hc : (17 / 32 : ℂ) = ((17 / 32 : ℝ) : ℂ) := by norm_num
    rw [hc, Complex.coe_smul]
  have herrR : ‖((D * D - (17 / 32 : ℝ) • D) - R) x‖ ≤ 16 * η := by
    rw [hR]
    have hcancel : D * D - (17 / 32 : ℝ) • D -
        (linearExtension φ (coefficientProduct (pairCoefficient r) (pairCoefficient r)) -
          (17 / 32 : ℝ) • D) = D * D -
        linearExtension φ (coefficientProduct (pairCoefficient r) (pairCoefficient r)) := by abel
    rw [hcancel]
    exact he16
  have hi : |(inner ℂ x (((D * D - (17 / 32 : ℝ) • D) - R) x)).re| ≤ 16 * η := by
    calc
      _ ≤ ‖inner ℂ x (((D * D - (17 / 32 : ℝ) • D) - R) x)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * ‖((D * D - (17 / 32 : ℝ) • D) - R) x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (16 * η) := mul_le_mul hx herrR (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hlower := (abs_le.mp hi).1
  rw [sub_apply, inner_sub_right, Complex.sub_re] at hlower
  change _ ≤ (inner ℂ x ((D * D - (17 / 32 : ℝ) • D) x)).re
  change _ ≤ (inner ℂ x (R x)).re at hbound
  linarith

theorem subgroup_idempotence_transfer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (φ : G → H →L[ℂ] H) (K : Subgroup G) (x : H) (η : ℝ)
    (herr : ∀ g h, ‖(φ g * φ h - φ (g * h)) x‖ ≤ η) :
    ‖(subgroupLinearAverage φ K * subgroupLinearAverage φ K - subgroupLinearAverage φ K) x‖ ≤ η := by
  have he := linearExtension_product_error φ (subgroupCoefficient K) (subgroupCoefficient K) x η herr
  simpa only [linearExtension_subgroup, subgroupCoefficient_idempotent,
    subgroupCoefficient_norm_sum, one_mul] using he

end PolyCounterexample.FinitePair
