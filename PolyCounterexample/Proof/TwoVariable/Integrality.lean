module

public import PolyCounterexample.Proof.TwoVariable.IntegralReadouts
public import PolyCounterexample.Proof.Quartic.FormalDegree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

/-- The certified scaling clears the denominators of every short encoded word. -/
theorem encodeWord_scaled_integer (w : MultiWord 37) (hw : w.length ≤ 4) :
    HasIntegerCoefficients ((81:ℚ) • encodeWord w) := by
  have hprod (ws : List (Fin 37)) :
      HasIntegerCoefficients ((3:ℚ)^ws.length • (ws.map (fun i => formalReadout i*corner)).prod) := by
    induction ws with
    | nil => simpa using (HasIntegerCoefficients.one : HasIntegerCoefficients (1:Polynomial2))
    | cons i ws ih =>
      have h := ((formalReadout_integer i).mul corner_three_integer).mul ih
      simp only [List.length_cons,List.map_cons,List.prod_cons]
      have he : (formalReadout i*((3:ℚ) • corner))*
          ((3:ℚ)^ws.length • (ws.map (fun j => formalReadout j*corner)).prod) =
          (3:ℚ)^(ws.length+1) • ((formalReadout i*corner)*
            (ws.map (fun j => formalReadout j*corner)).prod) := by
        simp only [mul_smul_comm,smul_mul_assoc,smul_smul,pow_succ]
      rwa [he] at h
  unfold encodeWord
  split
  · have h := corner_three_integer.nat_smul 27
    norm_num only [smul_smul] at h
    exact h
  · rw [FreeMonoid.lift_apply]
    have h := (hprod w.toList).nat_smul (3^(4-w.length))
    have he : ((3^(4-w.length):ℕ):ℚ)*(3:ℚ)^w.toList.length = 81 := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add]
      change (3:ℚ)^((4-w.length)+w.length) = 81
      rw [Nat.sub_add_cancel hw]
      norm_num
    rwa [smul_smul,he] at h

/-- The certified scaling clears denominators in encoded polynomials of degree at most four. -/
theorem encode_scaled_integer (p : FormalPolynomial) (hp : MultiDegreeLE p 4) :
    HasIntegerCoefficients ((81:ℚ) • encode p) := by
  unfold encode
  simp only [Finsupp.sum,Finset.smul_sum]
  apply HasIntegerCoefficients.finsetSum
  intro w hw
  rw [smul_comm]
  exact (encodeWord_scaled_integer w (hp w hw)).int_smul (p.coeff w)

/-- The explicitly scaled polynomial `G` has integer coefficients. -/
theorem G_scaled_integer : HasIntegerCoefficients ((81:ℚ) • ((24:ℚ) • G)) := by
  have h := encode_scaled_integer formalFFlat formalFFlat_degree
  have hi := (h.add h.star).nat_smul 12
  have he : (81:ℚ) • ((24:ℚ) • G) = (12:ℚ) •
      ((81:ℚ) • encode formalFFlat+star ((81:ℚ) • encode formalFFlat)) := by
    simp only [G,multiStar_smul,star_trivial,smul_add,smul_smul]
    module

  rw [he]
  exact hi

/-- The factor 81 clears at most four factors of e, including the empty
word, and the factor 24 clears the Hermitian symmetrization denominator. -/
theorem psi_integer : HasIntegerCoefficients psi := by
  have hchi : HasIntegerCoefficients ((24*(K:ℚ)) • chi) := by
    simpa only [Int.cast_mul,Int.cast_ofNat] using chi_integer.int_smul (24*K)
  have hpen := (hchi.pow 2).nat_smul 81
  have hone := (HasIntegerCoefficients.one : HasIntegerCoefficients (1:Polynomial2)).nat_smul 81
  norm_num only at hpen hone
  simpa only [psi,smul_add] using (hone.add G_scaled_integer).add hpen

end PolyCounterexample.TwoVariable
