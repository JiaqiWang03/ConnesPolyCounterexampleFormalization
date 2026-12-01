module

public import PolyCounterexample.Proof.Quartic.FactorWitness
public import PolyCounterexample.Proof.TwoVariable.WitnessNegative
public import PolyCounterexample.Proof.TwoVariable.WitnessNorms
public import PolyCounterexample.Proof.TwoVariable.WitnessMembership
public import PolyCounterexample.Proof.OperatorAlgebra.HermitianTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open GroupModel Quartic

local instance : NormedAlgebra ℚ FactorOperator where
  norm_smul_le q a := by
    rw [← Rat.cast_smul_eq_qsmul ℂ,norm_smul]
    have he : ‖(q:ℂ)‖ = ‖q‖ := by
      have hc : (q:ℂ) = ((q:ℝ):ℂ) := by norm_cast
      rw [hc,Complex.norm_real,Rat.norm_cast_real]
    rw [he]

/-- The factor-operator dictionary gives the required negative formal trace. -/
theorem factorDictionary_formal_negative :
    regularTrace (multiEval (R := ℤ) (formalValues factorDictionary) formalFFlat) = -1 := by
  rw [formalFFlat_evaluate factorDictionary factorDictionary_selfadjoint]
  have he : primitiveCoordinates factorDictionary = factorTuple37 := by
    funext i
    exact (factorTuple37_coordinates i).symm
  rw [he,factor_fFlat_negative]

/-- The factor witness evaluates `psi` to block trace `-81`. -/
theorem factorPair_negative : blockTrace regularTrace (evalPair factorX factorY psi) = -81 :=
  witness_psi_negative regularTrace regularTrace_one regularTrace_star factorDictionary
    factorDictionary_selfadjoint factorDictionary_formal_negative

/-- The first factor witness matrix is selfadjoint. -/
theorem factorX_selfadjoint : star factorX = factorX := witnessX_selfadjoint

/-- The second factor witness matrix is selfadjoint. -/
theorem factorY_selfadjoint : star factorY = factorY :=
  witnessY_selfadjoint factorDictionary factorDictionary_selfadjoint

/-- The first factor witness matrix is a contraction. -/
theorem factorX_contraction : ‖CStarMatrix.ofMatrix factorX‖ ≤ 1 := witnessX_contraction (A := FactorOperator)

/-- The second factor witness matrix is a contraction. -/
theorem factorY_contraction : ‖CStarMatrix.ofMatrix factorY‖ ≤ 1 :=
  witnessY_contraction (A := FactorOperator) factorDictionary factorDictionary_norm

/-- Entries of the first factor witness lie in the group von Neumann algebra. -/
theorem factorX_mem (i j : Fin 12) : factorX i j ∈ groupVonNeumann FactorGroup :=
  witnessX_mem (groupVonNeumann FactorGroup).toStarSubalgebra i j

/-- Entries of the second factor witness lie in the group von Neumann algebra. -/
theorem factorY_mem (i j : Fin 12) : factorY i j ∈ groupVonNeumann FactorGroup :=
  witnessY_mem (groupVonNeumann FactorGroup).toStarSubalgebra factorDictionary
    (fun u => groupRegularAlong_mem _ _) i j

/-- Packages the factor matrices as a negative two-variable operator witness. -/
theorem factor_two_variable_negative : FactorTwoVariableNegative :=
  ⟨fun i j => ⟨factorX_mem i j,factorY_mem i j⟩,factorX_selfadjoint,factorY_selfadjoint,
    factorX_contraction,factorY_contraction,factorPair_negative⟩

end PolyCounterexample.TwoVariable

namespace PolyCounterexample

/-- Proves the factor-extension specification from the concrete factor witness. -/
theorem factor_extension : FactorExtension :=
  ⟨GroupModel.specified_factor,Quartic.factor_quartic_negative,TwoVariable.factor_two_variable_negative⟩

end PolyCounterexample
