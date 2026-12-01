module

public import PolyCounterexample.Proof.Algebra.FinitePairGroup
public import ThomGame.Analysis.FiniteClassTwoAngle
public import ThomGame.Analysis.StarProjectionPairGap
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair

open GroupData ThomGame.Analysis

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {r : ℕ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The average of a representation over the scalar subgroup. -/
def scalarAverage (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) : H →L[ℂ] H :=
  finiteSubgroupAverage ρ (scalarSubgroup r)

/-- The average of a representation over the vector subgroup. -/
def vectorAverage (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) : H →L[ℂ] H :=
  finiteSubgroupAverage ρ (vectorSubgroup r)

/-- The sum of the scalar and vector projection Laplacians. -/
def pairLaplacian (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) : H →L[ℂ] H :=
  (1 - scalarAverage ρ) + (1 - vectorAverage ρ)

theorem pair_angle (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    ‖scalarAverage ρ * vectorAverage ρ - finiteSubgroupAverage ρ ⊤‖ ≤ (Real.sqrt 5)⁻¹ :=
  finiteClassTwo_pair_angle (commutator_central r) ρ
    (vectorSubgroup r) (scalarSubgroup r) (by rw [sup_comm, roots_generate])
    vectorSubgroup_commutes scalarSubgroup_commutes ((isFiveGroup r).to_subgroup _)

theorem gap_rational_lower : (17 / 32 : ℝ) ≤ 1 - (Real.sqrt 5)⁻¹ := by
  have hs : (32 / 15 : ℝ) ≤ Real.sqrt 5 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32 / 15) hs
  norm_num at hi
  linarith

theorem pairLaplacian_nonneg (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) : 0 ≤ pairLaplacian ρ :=
  add_nonneg (finiteSubgroupAverage_isStarProjection ρ (scalarSubgroup r)).one_sub.nonneg
    (finiteSubgroupAverage_isStarProjection ρ (vectorSubgroup r)).one_sub.nonneg

/-- The exact finite-group polynomial inequality used before approximate transfer
in Proposition 3.2. It applies to both r=1 and r=3, and all Hilbert representations. -/
theorem pair_polynomial (ρ : GroupData r →* (H ≃ₗᵢ[ℂ] H)) :
    (17 / 32 : ℝ) • pairLaplacian ρ ≤ pairLaplacian ρ * pairLaplacian ρ := by
  have h := starProjection_pair_residual_polynomial
    (finiteSubgroupAverage_isStarProjection ρ (scalarSubgroup r))
    (finiteSubgroupAverage_isStarProjection ρ (vectorSubgroup r))
    (finiteSubgroupAverage_isStarProjection ρ ⊤)
    (finiteSubgroupAverage_mul_of_le ρ (show scalarSubgroup r ≤ ⊤ from le_top))
    (finiteSubgroupAverage_mul_of_le ρ (show vectorSubgroup r ≤ ⊤ from le_top))
    (Real.sqrt 5)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (pair_angle ρ)
  exact (smul_le_smul_of_nonneg_right gap_rational_lower (pairLaplacian_nonneg ρ)).trans h

end PolyCounterexample.FinitePair
