module

public import PolyCounterexample.Spec.TwoVariableOperatorWitness
public import PolyCounterexample.Proof.TwoVariable.WitnessNegative
public import PolyCounterexample.Proof.TwoVariable.WitnessNorms
public import PolyCounterexample.Proof.TwoVariable.WitnessMembership
public import PolyCounterexample.Proof.Quartic.OperatorWitness
public import PolyCounterexample.Proof.OperatorAlgebra.HermitianTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open GroupModel Quartic Matrix

local instance : NormedAlgebra ℚ QuarticOperator where
  norm_smul_le q a := by
    rw [← Rat.cast_smul_eq_qsmul ℂ,norm_smul]
    have he : ‖(q:ℂ)‖ = ‖q‖ := by
      have hc : (q:ℂ) = ((q:ℝ):ℂ) := by norm_cast
      rw [hc,Complex.norm_real,Rat.norm_cast_real]
    rw [he]

/-- The designated operator-dictionary elements are selfadjoint. -/
theorem operatorDictionary_selfadjoint (u : Symbol) (hu : 15 ≤ u.val) :
    star (operatorDictionary u) = operatorDictionary u := by
  rw [operatorDictionary,← regularAlgebra_star,groupDictionary_selfadjoint u hu]

/-- Every operator-dictionary element is a contraction. -/
theorem operatorDictionary_norm (u : Symbol) : ‖operatorDictionary u‖ ≤ 1 := by
  apply operator_unitary_norm
  rw [operatorDictionary,← regularAlgebra_star,← map_mul,(groupDictionary_unitary u).1,map_one]

/-- The operator dictionary gives the required negative formal trace. -/
theorem operatorDictionary_formal_negative :
    regularTrace (multiEval (R := ℤ) (formalValues operatorDictionary) formalFFlat) = -1 := by
  rw [formalFFlat_evaluate operatorDictionary operatorDictionary_selfadjoint]
  have he : primitiveCoordinates operatorDictionary = operatorTuple37 := by
    funext i
    exact (regular_primitiveCoordinates groupDictionary i).symm
  rw [he,fFlat_operator_negative]

/-- The operator witness evaluates `psi` to block trace `-81`. -/
theorem operatorPair_negative : blockTrace regularTrace (evalPair operatorX operatorY psi) = -81 :=
  witness_psi_negative regularTrace regularTrace_one regularTrace_star operatorDictionary
    operatorDictionary_selfadjoint operatorDictionary_formal_negative

/-- The first operator witness matrix is selfadjoint. -/
theorem operatorX_selfadjoint : star operatorX = operatorX := witnessX_selfadjoint

/-- The second operator witness matrix is selfadjoint. -/
theorem operatorY_selfadjoint : star operatorY = operatorY :=
  witnessY_selfadjoint operatorDictionary operatorDictionary_selfadjoint

/-- The first operator witness matrix is a contraction. -/
theorem operatorX_contraction : ‖CStarMatrix.ofMatrix operatorX‖ ≤ 1 := witnessX_contraction (A := QuarticOperator)

/-- The second operator witness matrix is a contraction. -/
theorem operatorY_contraction : ‖CStarMatrix.ofMatrix operatorY‖ ≤ 1 :=
  witnessY_contraction (A := QuarticOperator) operatorDictionary operatorDictionary_norm

/-- Entries of the first operator witness lie in the group von Neumann algebra. -/
theorem operatorX_mem (i j : Fin 12) : operatorX i j ∈ groupVonNeumann Lambda :=
  witnessX_mem (groupVonNeumann Lambda).toStarSubalgebra i j

/-- Entries of the second operator witness lie in the group von Neumann algebra. -/
theorem operatorY_mem (i j : Fin 12) : operatorY i j ∈ groupVonNeumann Lambda :=
  witnessY_mem (groupVonNeumann Lambda).toStarSubalgebra operatorDictionary (fun u => regularAlgebra_mem _) i j

/-- Packages the concrete matrices as a negative two-variable operator witness. -/
theorem two_variable_operator_negative : TwoVariableOperatorNegative :=
  ⟨fun i j => ⟨operatorX_mem i j,operatorY_mem i j⟩,operatorX_selfadjoint,operatorY_selfadjoint,
    operatorX_contraction,operatorY_contraction,operatorPair_negative⟩

end PolyCounterexample.TwoVariable
