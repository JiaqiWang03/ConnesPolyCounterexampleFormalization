module

public import PolyCounterexample.Spec.QuarticWitness
public import PolyCounterexample.Proof.OperatorAlgebra.WeakClosure

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- Bounded operators on the group Hilbert space of `Lambda`. -/
abbrev QuarticOperator := GroupHilbert Lambda →L[ℂ] GroupHilbert Lambda

/-- Realize the 37 primitive group-algebra coordinates as bounded operators. -/
def operatorTuple37 (j : Fin 37) : QuarticOperator := regularAlgebra (groupTuple37 j)

/-- The specified selfadjoint contraction witness in the actual L(Λ). -/
def QuarticNegative : Prop := QuarticGroupNegative ∧
  (∀ j, operatorTuple37 j ∈ groupVonNeumann Lambda ∧
    IsSelfAdjoint (operatorTuple37 j) ∧ ‖operatorTuple37 j‖ ≤ 1) ∧
  regularTrace (evalGaussian operatorTuple37 fFlat) = -1 ∧
  regularTrace (evalGaussian operatorTuple37 fFour) = -1

end PolyCounterexample.Quartic
