module

public import PolyCounterexample.Spec.OperatorWitness
public import PolyCounterexample.Proof.Algebra.ExactGroupRelations
public import PolyCounterexample.Proof.Matrix.Positivity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel

/-- The distinguishing polynomial has negative regular trace on the concrete operator tuple. -/
theorem concrete_operator_negative : regularTrace (eval operatorTuple f) = -1 := by
  change regularTrace (eval (fun j => leftRegular (sixTuple j)) f) = -1
  rw [← regular_eval,regularTrace_algebra]
  exact concrete_polynomial_negative

/-- Every generator in the concrete operator tuple is selfadjoint. -/
theorem concrete_operator_selfadjoint (j : Fin 6) : IsSelfAdjoint (operatorTuple j) := by
  change star (leftRegular (sixTuple j)) = leftRegular (sixTuple j)
  rw [leftRegular_star,(eq_inv_of_mul_eq_one_left (sixTuple_involutions j)).symm]

/-- The concrete left-regular operators supply the required von Neumann witness. -/
theorem concrete_vonNeumann_witness : ConcreteVonNeumannWitness := by
  refine ⟨fun j => ?_,concrete_operator_negative⟩
  exact ⟨leftRegular_mem (sixTuple j),concrete_operator_selfadjoint j,
    (leftRegular_unitary (sixTuple j)).1,(leftRegular_unitary (sixTuple j)).2,
    leftRegular_norm_le_one (sixTuple j)⟩

/-- The matrix positivity theorem and concrete operator witness form the main counterexample. -/
theorem main_counterexample : MainCounterexample :=
  ⟨polynomial_hermitian M,polynomial_support_card M M_pos,polynomial_degree M M_pos,
    matrix_positive,concrete_vonNeumann_witness⟩

end PolyCounterexample
