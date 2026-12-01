module

public import PolyCounterexample.Proof.Spectral.FinitePairPositive
public import PolyCounterexample.Proof.Spectral.FiniteConvolutionRoot
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteRegular

open ThomGame.Analysis
open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem subgroup_average_commutes_right (K : Subgroup G) (h : G) :
    Commute (finiteSubgroupAverage representation K) (rightOperator h) := by
  letI := Fintype.ofFinite K
  change Commute (finiteUnitaryAverage (representation.comp K.subtype)) (rightOperator h)
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp, finiteUnitaryAverage_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (fun T : Space G →L[ℂ] Space G => T v) (left_right_commute g.val h).eq

end PolyCounterexample.FiniteRegular

namespace PolyCounterexample.FinitePair

open GroupData ThomGame.Analysis FiniteRegular
open scoped BigOperators

theorem regular_pair_commutes_right (r : ℕ) (g : GroupData r) :
    Commute (pairPositivePolynomial (representation (G := GroupData r))) (rightOperator g) := by
  have hP := subgroup_average_commutes_right (scalarSubgroup r) g
  have hQ := subgroup_average_commutes_right (vectorSubgroup r) g
  have hD : Commute (pairLaplacian (representation (G := GroupData r))) (rightOperator g) :=
    ((Commute.one_left _).sub_left hP).add_left ((Commute.one_left _).sub_left hQ)
  exact (hD.mul_left hD).sub_left (hD.smul_left (17 / 32 : ℝ))

/-- A finite coefficient realization of the square-root bound (3.7) for the
universal pair groups. The r=1 and r=3 cases cover the three required pairs. -/
theorem finite_pair_coefficient_certificate (r : ℕ) :
    ∃ a : GroupData r → ℂ,
      star (convolution a) * convolution a =
        pairPositivePolynomial (representation (G := GroupData r)) ∧
      (∑ g, ‖a g‖) ^ 2 ≤ 3 * (5 * (5 ^ r * 5 ^ r) : ℕ) := by
  obtain ⟨a, heq, hnorm⟩ := positive_convolution_square_root
    (pairPositivePolynomial (representation (G := GroupData r)))
    (pairPositivePolynomial_nonneg _) (regular_pair_commutes_right r)
  refine ⟨a, heq, ?_⟩
  have hp := pairPositivePolynomial_norm_lt_three (representation (G := GroupData r))
  have hb := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (Fintype.card (GroupData r)))
  rw [cardinality] at hnorm hb
  calc
    _ ≤ _ := hnorm.trans hb
    _ = _ := by push_cast; ring

end PolyCounterexample.FinitePair
