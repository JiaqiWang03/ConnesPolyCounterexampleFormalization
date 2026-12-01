module

public import PolyCounterexample.Spec.II1Factor
public import PolyCounterexample.Spec.GroupRepresentation
public import PolyCounterexample.Spec.QuarticWitness
public import PolyCounterexample.Spec.TwoVariableOperatorWitness

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel

/-- Bounded operators on the group Hilbert space of the specified factor group. -/
abbrev FactorOperator := GroupHilbert FactorGroup →L[ℂ] GroupHilbert FactorGroup

namespace Quartic

/-- Transport the quartic dictionary along the inclusion into the factor group. -/
def factorDictionary (u : Symbol) : FactorOperator := groupRegularAlong lambdaToFactor (groupDictionary u)

/-- Transport the 37 primitive coordinates into the factor representation. -/
def factorTuple37 (j : Fin 37) : FactorOperator := groupRegularAlong lambdaToFactor (groupTuple37 j)

/-- The quartic negative-witness conditions in the specified II₁ factor. -/
def FactorQuarticNegative : Prop :=
  (∀ j, factorTuple37 j ∈ groupVonNeumann FactorGroup ∧
    IsSelfAdjoint (factorTuple37 j) ∧ ‖factorTuple37 j‖ ≤ 1) ∧
  regularTrace (evalGaussian factorTuple37 fFlat) = -1 ∧
  regularTrace (evalGaussian factorTuple37 fFour) = -1

end Quartic

namespace TwoVariable

/-- The first block-matrix operator, transported to the specified factor. -/
def factorX : Matrix (Fin 12) (Fin 12) FactorOperator := witnessX

/-- The second block-matrix operator, built from the transported dictionary. -/
def factorY : Matrix (Fin 12) (Fin 12) FactorOperator := witnessY Quartic.factorDictionary

/-- The two-variable negative-witness conditions in the specified II₁ factor. -/
def FactorTwoVariableNegative : Prop :=
  (∀ i j, factorX i j ∈ groupVonNeumann FactorGroup ∧ factorY i j ∈ groupVonNeumann FactorGroup) ∧
  star factorX = factorX ∧ star factorY = factorY ∧
  ‖CStarMatrix.ofMatrix factorX‖ ≤ 1 ∧ ‖CStarMatrix.ofMatrix factorY‖ ≤ 1 ∧
  blockTrace regularTrace (evalPair factorX factorY psi) = -81

end TwoVariable

/-- Both original negative witnesses in the specified separable II₁ factor. -/
def FactorExtension : Prop := GroupModel.SpecifiedFactor ∧ Quartic.FactorQuarticNegative ∧
  TwoVariable.FactorTwoVariableNegative

end PolyCounterexample
