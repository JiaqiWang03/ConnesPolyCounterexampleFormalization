module

public import PolyCounterexample.Proof.Certificates.IntegerData.ArithmeticChecks
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.IntegerData

open scoped BigOperators

theorem sumInts_eq_sum_range (f : ℕ → ℤ) (n : ℕ) :
    sumInts f 0 n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumInts]
  | succ n ih => rw [sumInts, ih, Finset.sum_range_succ]; simp

theorem sumInts_eq_sum_fin (f : ℕ → ℤ) (n : ℕ) :
    sumInts f 0 n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range, sumInts_eq_sum_range]

/-- A residual coefficient as a real number. -/
def residualCoefficient (i : Fin 5455) : ℝ :=
  (residualNumerators.get i.val : ℝ) / residualDenominator

/-- A basis-pair residual contribution normalized by the common denominator. -/
def normalizedDifferenceCoefficient (i : Fin 14641) : ℝ :=
  (differenceCoefficient i.val : ℝ) / residualDenominator

theorem residual_denominator_pos : (0 : ℝ) < residualDenominator := by
  norm_num [residualDenominator]

theorem residual_coefficient_sum : ∑ i, residualCoefficient i = 0 := by
  have hi : ∑ i : Fin 5455, residualNumerators.get i.val = 0 := by
    rw [← sumInts_eq_sum_fin, residual_augmentation]
  have hr : ∑ i : Fin 5455, (residualNumerators.get i.val : ℝ) = 0 := by exact_mod_cast hi
  simp only [residualCoefficient]
  rw [← Finset.sum_div, hr, zero_div]

theorem residual_coefficient_norm :
    ∑ i, |residualCoefficient i| = (residualL1Numerator : ℝ) / residualDenominator := by
  have hi : ∑ i : Fin 5455, |residualNumerators.get i.val| = residualL1Numerator := by
    rw [← sumInts_eq_sum_fin (fun j => |residualNumerators.get j|) 5455, residual_absolute_sum]
  have hr : ∑ i : Fin 5455, |(residualNumerators.get i.val : ℝ)| = (residualL1Numerator : ℝ) := by
    exact_mod_cast hi
  simp only [residualCoefficient, abs_div, abs_of_pos residual_denominator_pos]
  rw [← Finset.sum_div, hr]

/-- The residual `L¹` mass leaves the required margin. -/
theorem residual_margin :
    (1 / 6 : ℝ) ≤ 701 / 2500 - 8 * ∑ i, |residualCoefficient i| := by
  rw [residual_coefficient_norm]
  norm_num [residualL1Numerator, residualDenominator]

theorem normalized_difference_budget :
    ∑ i, |normalizedDifferenceCoefficient i| < (2 : ℝ) ^ 40 := by
  have hi : ∑ i : Fin 14641, |differenceCoefficient i.val| = coefficientL1Numerator := by
    rw [← sumInts_eq_sum_fin (fun j => |differenceCoefficient j|) 14641, coefficient_absolute_sum]
  have hr : ∑ i : Fin 14641, |(differenceCoefficient i.val : ℝ)| = (coefficientL1Numerator : ℝ) := by
    exact_mod_cast hi
  simp only [normalizedDifferenceCoefficient, abs_div, abs_of_pos residual_denominator_pos]
  rw [← Finset.sum_div, hr]
  apply (div_lt_iff₀ residual_denominator_pos).mpr
  exact_mod_cast coefficient_budget

end PolyCounterexample.Certificate.IntegerData
