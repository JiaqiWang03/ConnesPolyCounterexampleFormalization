module

public import PolyCounterexample.Proof.Certificates.IntegerData.ArithmeticSemantics
public import PolyCounterexample.Proof.Certificates.IntegerData.Nodes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.IntegerData

open scoped BigOperators

/-- The derivation depth assigned to an indexed basis product. -/
def productDepth (k : ℕ) : ℕ := (nodes.get (productNodes.get k)).depth

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem weighted_absolute_sum :
    sumInts (fun k => |differenceCoefficient k| * (productDepth k : ℤ)) 0 14641 =
      9579472451628490960 := by decide

/-- The depth-weighted normalized residual mass is at most 1000. -/
theorem weighted_coefficient_budget :
    (∑ k : Fin 14641, |normalizedDifferenceCoefficient k| * (productDepth k.val : ℝ)) ≤ 1000 := by
  have hi : (∑ k : Fin 14641, |differenceCoefficient k.val| * (productDepth k.val : ℤ)) =
      9579472451628490960 := by
    rw [← sumInts_eq_sum_fin (fun k => |differenceCoefficient k| * (productDepth k : ℤ)) 14641,
      weighted_absolute_sum]
  have hr : (∑ k : Fin 14641, |(differenceCoefficient k.val : ℝ)| * (productDepth k.val : ℝ)) =
      9579472451628490960 := by exact_mod_cast hi
  simp only [normalizedDifferenceCoefficient, abs_div, abs_of_pos residual_denominator_pos,
    div_mul_eq_mul_div]
  rw [← Finset.sum_div, hr]
  norm_num [residualDenominator]

end PolyCounterexample.Certificate.IntegerData
