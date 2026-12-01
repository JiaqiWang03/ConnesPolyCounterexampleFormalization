module

public import PolyCounterexample.Proof.OperatorAlgebra.WeakClosure
public import PolyCounterexample.Proof.Algebra.SixInvolutions

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel

/-- The exact tuple (2.14), realized in the left group von Neumann algebra. -/
def operatorTuple (j : Fin 6) : GroupHilbert Lambda →L[ℂ] GroupHilbert Lambda := leftRegular (sixTuple j)

/-- The original tuple is a contractive unitary witness with negative trace in `L(Λ)`. -/
def ConcreteVonNeumannWitness : Prop :=
  (∀ j, operatorTuple j ∈ groupVonNeumann Lambda ∧ IsSelfAdjoint (operatorTuple j) ∧
    star (operatorTuple j)*operatorTuple j = 1 ∧ operatorTuple j*star (operatorTuple j) = 1 ∧
    ‖operatorTuple j‖ ≤ 1) ∧ regularTrace (eval operatorTuple f) = -1

/-- The complete assertions of Theorem 1.1 for the fixed polynomial and fixed group tuple. -/
def MainCounterexample : Prop :=
  IsHermitian f ∧ f.coeff.support.card = 33 ∧ totalDegree f = 72 ∧
    MatrixPositive ∧ ConcreteVonNeumannWitness

end PolyCounterexample
