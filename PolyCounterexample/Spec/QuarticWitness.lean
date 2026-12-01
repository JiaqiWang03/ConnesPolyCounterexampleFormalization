module

public import PolyCounterexample.Proof.Quartic.GroupDictionary
public import PolyCounterexample.Spec.QuarticCollection

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- The group element used for the distinguished order-five coordinate. -/
def groupZ : GroupAlgebra Lambda := groupUnit (sixEvaluation Readout.z)

/-- Realize each quartic dictionary symbol in the group algebra of `Lambda`. -/
def groupDictionary (j : Symbol) : GroupAlgebra Lambda :=
  if j = D.sz then fifthSymmetry groupZ else groupUnit (sixEvaluation (groupWords j))

/-- Expand the group dictionary into 37 selfadjoint primitive coordinates. -/
def groupTuple37 : Fin 37 → GroupAlgebra Lambda := primitiveCoordinates groupDictionary

/-- The exact algebraic part of the Appendix A negative evaluation. -/
def QuarticGroupNegative : Prop :=
  (∀ j, star (groupTuple37 j) = groupTuple37 j) ∧
  evalGaussian groupTuple37 q14 = 0 ∧
  groupTrace (evalGaussian groupTuple37 fFlat) = -1 ∧
  groupTrace (evalGaussian groupTuple37 fFour) = -1

end PolyCounterexample.Quartic
