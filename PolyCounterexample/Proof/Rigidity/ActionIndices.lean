module

public import PolyCounterexample.Proof.Rigidity.RecoverySymmetries
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

/-- The cyclic-orbit index associated with each of the six actions. -/
def actionOrbitIndex : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

/-- Whether an action uses the reflected generator `q * a * q`. -/
def actionIsReflected : Fin 6 → Bool := ![false,true,true,false,false,true]

/-- Away from its paired root, an action has the required relative index. -/
theorem action_fixed_index (j : Fin 6) (k : Fin 3) (h : k ≠ (FullRelations.actionPair j).2) :
    k-actionOrbitIndex j ≠ (if actionIsReflected j then 2 else 1) := by
  fin_cases j <;> fin_cases k
  all_goals first | decide | exact False.elim (h (by decide))

open ThomGame.Analysis

/-- The six dictionary actions are cyclic or reflected three-orbits. -/
theorem full_action_orbit {n : ℕ} (x a t z q : UnitaryMatrix n) (j : Fin 6) :
    FullRelations.actionTuple (UnitaryReadout.full x a t z q) j =
      if actionIsReflected j then threeOrbit (t^2) (q*a*q) (actionOrbitIndex j)
      else threeOrbit (t^2) a (actionOrbitIndex j) := by
  fin_cases j <;> simp [actionIsReflected, actionOrbitIndex, threeOrbit, FullRelations.actionTuple,
    FullRelations.actionGenerator, UnitaryReadout.full, UnitaryReadout.b,
    UnitaryReadout.aPlus, UnitaryReadout.r]

/-- The five basic dictionary entries in terms of the readout parameters. -/
theorem full_basic_values {n : ℕ} (x a t z q : UnitaryMatrix n) (g : Fin 5) :
    UnitaryReadout.full x a t z q (FullRelations.basic g) =
      ![x,q*x*q,z,threeOrbit (t^2) z 1,threeOrbit (t^2) z 2] g := by
  fin_cases g <;> simp [UnitaryReadout.full, FullRelations.basic, FullRelations.x, FullRelations.y,
    FullRelations.z, FullRelations.finiteGenerator, FiniteRelations.x, FiniteRelations.y,
    FiniteRelations.z, UnitaryReadout.y, UnitaryReadout.z2, UnitaryReadout.z3, UnitaryReadout.r, threeOrbit]

end PolyCounterexample.Rigidity
