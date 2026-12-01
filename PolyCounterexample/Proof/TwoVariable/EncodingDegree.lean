module

public import PolyCounterexample.Proof.TwoVariable.Readouts
public import PolyCounterexample.Proof.Quartic.FormalDegree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

/-- Encoding a word of length at most four has degree at most 48. -/
theorem encodeWord_degree (w : MultiWord 37) (hw : w.length ≤ 4) : MultiDegreeLE (encodeWord w) 48 := by
  have hprod (ws : List (Fin 37)) :
      MultiDegreeLE ((ws.map (fun i => formalReadout i*corner)).prod) (12*ws.length) := by
    induction ws with
    | nil => simpa using (MultiDegreeLE.one : MultiDegreeLE (1:Polynomial2) 0)
    | cons i ws ih =>
      have h := ((formalReadout_degree i).mul corner_degree).mul ih
      simpa only [List.map_cons,List.prod_cons,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm] using h
  unfold encodeWord
  split
  · exact corner_degree.mono (by decide)
  · rw [FreeMonoid.lift_apply]
    exact (hprod w.toList).mono (by change 12*w.length ≤ 48; omega)

/-- Encoding preserves the stated degree bound for polynomials of degree at most four. -/
theorem encode_degree (p : FormalPolynomial) (hp : MultiDegreeLE p 4) : MultiDegreeLE (encode p) 48 := by
  apply MultiDegreeLE.finsetSum
  intro w hw
  exact (encodeWord_degree w (hp w hw)).smul _

/-- The polynomial `G` has degree at most 48. -/
theorem G_degree : MultiDegreeLE G 48 :=
  ((encode_degree formalFFlat formalFFlat_degree).add (encode_degree formalFFlat formalFFlat_degree).star).smul _

/-- The two-variable polynomial `psi` has degree at most 48. -/
theorem psi_degree : MultiDegreeLE psi 48 := by
  have hpen : MultiDegreeLE (((24*(K:ℚ)) • chi)^2) 8 := (chi_degree.smul _).pow 2
  exact ((MultiDegreeLE.one.add (G_degree.smul 24)).add (hpen.mono (by decide))).smul 81

end PolyCounterexample.TwoVariable
