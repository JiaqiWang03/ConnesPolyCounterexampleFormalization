module

public import PolyCounterexample.Proof.Spectral.FiniteRegularRepresentation
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Bound the squared `ℓ¹` norm of an operator's identity column by its
operator norm and the group cardinality. -/
theorem coefficient_norm_budget (T : Space G →L[ℂ] Space G) :
    (∑ g, ‖T (delta 1) g‖) ^ 2 ≤ (Fintype.card G : ℝ) * ‖T‖ ^ 2 := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G)
    (fun g => ‖T (delta 1) g‖) (fun _ => (1 : ℝ))
  have hδ : ‖(delta (1 : G))‖ = 1 := by simp [delta]
  have ht : ‖T (delta 1)‖ ≤ ‖T‖ := by
    simpa only [hδ, mul_one] using T.le_opNorm (delta 1)
  calc
    _ ≤ (∑ g, ‖T (delta 1) g‖ ^ 2) * (Fintype.card G : ℝ) := by simpa using hc
    _ = (Fintype.card G : ℝ) * ‖T (delta 1)‖ ^ 2 := by
      rw [← EuclideanSpace.norm_sq_eq, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht) (Nat.cast_nonneg _)

/-- Positive finite convolution operators have a square root in the same
finite group algebra, with the coefficient estimate needed in (3.7). -/
theorem positive_convolution_square_root (T : Space G →L[ℂ] Space G)
    (hpos : 0 ≤ T) (hcomm : ∀ g, Commute T (rightOperator g)) :
    ∃ a : G → ℂ,
      star (convolution a) * convolution a = T ∧
      (∑ g, ‖a g‖) ^ 2 ≤ (Fintype.card G : ℝ) * ‖T‖ := by
  let S := CFC.sqrt T
  have hs : IsSelfAdjoint S := (CFC.sqrt_nonneg T).isSelfAdjoint
  have he : S * S = T := CFC.sqrt_mul_sqrt_self T hpos
  have hScomm (g : G) : Commute S (rightOperator g) :=
    (hcomm g).cfcₙ_nnreal NNReal.sqrt
  let a : G → ℂ := fun g => S (delta 1) g
  have ha : S = convolution a := commuting_right_eq_convolution S hScomm
  refine ⟨a, ?_, ?_⟩
  · rw [← ha, hs.star_eq, he]
  · have hn : ‖S‖ ^ 2 = ‖T‖ := by
      have hnorm : ‖star S * S‖ = ‖S‖ * ‖S‖ := CStarRing.norm_star_mul_self
      rw [hs.star_eq, he] at hnorm
      simpa only [pow_two] using hnorm.symm
    simpa only [hn] using coefficient_norm_budget S

end PolyCounterexample.FiniteRegular
