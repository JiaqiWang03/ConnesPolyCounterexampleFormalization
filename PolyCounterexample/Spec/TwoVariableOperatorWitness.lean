module

public import PolyCounterexample.Spec.TwoVariableWitness
public import PolyCounterexample.Spec.BlockTrace
public import PolyCounterexample.Spec.QuarticOperatorWitness
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open GroupModel Quartic

/-- Realize the quartic dictionary in the regular operator representation. -/
def operatorDictionary (u : Symbol) : QuarticOperator := regularAlgebra (groupDictionary u)

/-- Twelve-by-twelve matrices with entries in the quartic operator algebra. -/
abbrev BlockOperator := Matrix (Fin 12) (Fin 12) QuarticOperator

/-- The diagonal block operator in the two-variable witness. -/
def operatorX : BlockOperator := witnessX

/-- The adjacency-and-payload block operator in the two-variable witness. -/
def operatorY : BlockOperator := witnessY operatorDictionary

/-- The exact twelve-block pair over L(Λ), with its operator norm and normalized trace. -/
def TwoVariableOperatorNegative : Prop :=
  (∀ i j, operatorX i j ∈ groupVonNeumann Lambda ∧ operatorY i j ∈ groupVonNeumann Lambda) ∧
  star operatorX = operatorX ∧ star operatorY = operatorY ∧
  ‖CStarMatrix.ofMatrix operatorX‖ ≤ 1 ∧ ‖CStarMatrix.ofMatrix operatorY‖ ≤ 1 ∧
  blockTrace regularTrace (evalPair operatorX operatorY psi) = -81

end PolyCounterexample.TwoVariable
