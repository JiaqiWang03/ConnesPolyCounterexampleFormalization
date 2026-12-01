module

public import PolyCounterexample.Proof.OperatorAlgebra.HyperfiniteMoments
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open Matrix
open scoped Matrix.Norms.L2Operator
variable {G : Type*} [Group G] (H : Subgroup G) [Fintype H]
local instance subgroupFourierDecEqG : DecidableEq G := Classical.decEq G
local instance subgroupFourierDecEqH : DecidableEq H := Classical.decEq H

/-- Truncate the identity-vector coefficients to a finite subgroup and represent them as an operator. -/
def subgroupFourier (T : GroupHilbert G →L[ℂ] GroupHilbert G) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  ∑ h : H, T (delta 1) h • leftRegular (h : G)

/-- Pointwise formula for finite-subgroup Fourier approximation. -/
theorem subgroupFourier_apply (T : GroupHilbert G →L[ℂ] GroupHilbert G) (v : GroupHilbert G) (g : G) :
    subgroupFourier H T v g = ∑ h : H, T (delta 1) h * v ((h : G)⁻¹*g) := by
  simp only [subgroupFourier,ContinuousLinearMap.sum_apply]
  change (lp.evalCLM (E := fun _ : G => ℂ) (p := 2) (𝕜 := ℂ) g)
    (∑ h : H, (T (delta 1) h • leftRegular (h : G)) v) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro h _
  change T (delta 1) h * leftRegular (h : G) v g = _
  rw [leftRegular_apply]

/-- The finite-dimensional slice of a vector along a right coset of a subgroup. -/
def subgroupSlice (v : GroupHilbert G) (g : G) : EuclideanSpace ℂ H :=
  WithLp.toLp 2 (fun h => v ((h : G)*g))

/-- The squared norm on the group Hilbert space is the sum of squared coordinate norms. -/
theorem groupHilbert_norm_sq (v : GroupHilbert G) : ‖v‖^2 = ∑' g : G, ‖v g‖^2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v

/-- Squared coordinate norms of a square-summable vector are summable. -/
theorem groupHilbert_summable_norm_sq (v : GroupHilbert G) : Summable (fun g : G => ‖v g‖^2) := by
  simpa using (lp.memℓp v).summable (by norm_num : (0:ℝ) < (2:ENNReal).toReal)

/-- The squared norm of a subgroup slice is the finite sum over that coset. -/
theorem subgroupSlice_norm_sq (v : GroupHilbert G) (g : G) :
    ‖subgroupSlice H v g‖^2 = ∑ h : H, ‖v ((h : G)*g)‖^2 := EuclideanSpace.norm_sq_eq _

/-- The squared norms of all right-coset slices are summable. -/
theorem subgroupSlice_summable (v : GroupHilbert G) : Summable (fun g => ‖subgroupSlice H v g‖^2) := by
  simp_rw [subgroupSlice_norm_sq]
  apply summable_sum
  intro h _
  exact (Equiv.summable_iff (Equiv.mulLeft (h : G))).mpr (groupHilbert_summable_norm_sq v)

/-- Summing squared slice norms counts every group coordinate once for each subgroup element. -/
theorem subgroupSlice_tsum (v : GroupHilbert G) :
    ∑' g : G, ‖subgroupSlice H v g‖^2 = (Fintype.card H : ℝ)*‖v‖^2 := by
  simp_rw [subgroupSlice_norm_sq]
  rw [Summable.tsum_finsetSum]
  · calc
      _ = ∑ _h : H, ‖v‖^2 := by
        apply Finset.sum_congr rfl
        intro h _
        exact (Equiv.tsum_eq (Equiv.mulLeft (h : G)) (fun g => ‖v g‖^2)).trans
          (groupHilbert_norm_sq v).symm
      _ = _ := by simp
  · intro h _
    exact (Equiv.summable_iff (Equiv.mulLeft (h : G))).mpr (groupHilbert_summable_norm_sq v)

/-- On each coset slice, Fourier approximation acts by the compressed matrix. -/
theorem subgroupFourier_slice (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ groupVonNeumann G) (v : GroupHilbert G) (g : G) :
    subgroupSlice H (subgroupFourier H T v) g =
      Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) (compressionMatrix H.subtype Subtype.coe_injective T) (subgroupSlice H v g) := by
  ext i
  change subgroupFourier H T v ((i : G)*g) =
    ∑ j : H, compressionMatrix H.subtype Subtype.coe_injective T i j * v ((j : G)*g)
  rw [subgroupFourier_apply]
  apply Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight i))
  intro h
  change T (delta 1) h*v ((h : G)⁻¹*((i : G)*g)) =
    compressionMatrix H.subtype Subtype.coe_injective T i (h⁻¹*i)*v ((↑(h⁻¹*i) : G)*g)
  rw [compressionMatrix_convolution H.subtype Subtype.coe_injective T hT]
  simp [mul_assoc]

/-- Finite-subgroup Fourier approximation does not increase the operator norm. -/
theorem subgroupFourier_norm_le (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ groupVonNeumann G) : ‖subgroupFourier H T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have hb (g : G) : ‖subgroupSlice H (subgroupFourier H T v) g‖^2 ≤
      ‖T‖^2*‖subgroupSlice H v g‖^2 := by
    rw [subgroupFourier_slice H T hT]
    have hn := (Matrix.toEuclideanCLM (n := H) (𝕜 := ℂ) (compressionMatrix H.subtype Subtype.coe_injective T)).le_opNorm
      (subgroupSlice H v g)
    rw [Matrix.l2_opNorm_toEuclideanCLM] at hn
    have hm := compressionMatrix_norm_le H.subtype Subtype.coe_injective T
    have hn' := hn.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn' 2
  have hs := (subgroupSlice_summable H (subgroupFourier H T v)).tsum_le_tsum hb
    ((subgroupSlice_summable H v).mul_left (‖T‖^2))
  rw [subgroupSlice_tsum,tsum_mul_left,subgroupSlice_tsum] at hs
  have hc : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  have hsq : ‖subgroupFourier H T v‖^2 ≤ (‖T‖*‖v‖)^2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

end PolyCounterexample.GroupModel
