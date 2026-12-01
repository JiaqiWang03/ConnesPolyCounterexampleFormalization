module

public import PolyCounterexample.Proof.Spectral.FinitePairGap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair

open GroupData ThomGame.Analysis

variable {r : ℕ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The nonnegative residual polynomial in the pair Laplacian. -/
def pairPositivePolynomial (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) : H →L[ℂ] H :=
  pairLaplacian ρ * pairLaplacian ρ - (17 / 32 : ℝ) • pairLaplacian ρ

theorem pairPositivePolynomial_nonneg (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    0 ≤ pairPositivePolynomial ρ := sub_nonneg.mpr (pair_polynomial ρ)

theorem pairLaplacian_complement_nonneg (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    0 ≤ (2 : ℝ) • (1 : H →L[ℂ] H) - pairLaplacian ρ := by
  have he : (2 : ℝ) • (1 : H →L[ℂ] H) - pairLaplacian ρ = scalarAverage ρ + vectorAverage ρ := by
    rw [pairLaplacian, two_smul ℝ]
    abel
  rw [he]
  exact add_nonneg (finiteSubgroupAverage_isStarProjection ρ (scalarSubgroup r)).nonneg
    (finiteSubgroupAverage_isStarProjection ρ (vectorSubgroup r)).nonneg

theorem pairPositivePolynomial_le (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    pairPositivePolynomial ρ ≤ (47 / 16 : ℝ) • (1 : H →L[ℂ] H) := by
  let D := pairLaplacian ρ
  let E := (2 : ℝ) • (1 : H →L[ℂ] H) - D
  have hD : 0 ≤ D := pairLaplacian_nonneg ρ
  have hE : 0 ≤ E := pairLaplacian_complement_nonneg ρ
  have hcomm : Commute D E := by
    change D * ((2 : ℝ) • 1 - D) = ((2 : ℝ) • 1 - D) * D
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hp := add_nonneg (smul_nonneg (by norm_num : (0 : ℝ) ≤ 47 / 32) hE)
    (hcomm.mul_nonneg hD hE)
  have he : (47 / 32 : ℝ) • E + D * E =
      (47 / 16 : ℝ) • (1 : H →L[ℂ] H) - pairPositivePolynomial ρ := by
    dsimp only [E, D, pairPositivePolynomial]
    simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    module
  rw [he] at hp
  exact sub_nonneg.mp hp

theorem pairPositivePolynomial_norm_lt_three (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    ‖pairPositivePolynomial ρ‖ < 3 := by
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap (pairPositivePolynomial ρ)
    (by norm_num : (0 : ℝ) ≤ 47 / 16) (pairPositivePolynomial_nonneg ρ)).mpr
      (by simpa only [Algebra.algebraMap_eq_smul_one] using pairPositivePolynomial_le ρ)
  exact h.trans_lt (by norm_num)

/-- Take a self-adjoint square root of the pair polynomial with squared norm
strictly less than three. -/
theorem pairPositivePolynomial_square_root (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    ∃ S : H →L[ℂ] H, IsSelfAdjoint S ∧ S * S = pairPositivePolynomial ρ ∧ ‖S‖ ^ 2 < 3 := by
  let S := CFC.sqrt (pairPositivePolynomial ρ)
  have hS : IsSelfAdjoint S := (CFC.sqrt_nonneg _).isSelfAdjoint
  have hsq : S * S = pairPositivePolynomial ρ := CFC.sqrt_mul_sqrt_self _ (pairPositivePolynomial_nonneg ρ)
  refine ⟨S, hS, hsq, ?_⟩
  have hn : ‖S‖ ^ 2 = ‖pairPositivePolynomial ρ‖ := by
    have hnorm : ‖star S * S‖ = ‖S‖ * ‖S‖ := CStarRing.norm_star_mul_self
    rw [hS.star_eq, hsq] at hnorm
    simpa only [pow_two] using hnorm.symm
  rw [hn]
  exact pairPositivePolynomial_norm_lt_three ρ

end PolyCounterexample.FinitePair
