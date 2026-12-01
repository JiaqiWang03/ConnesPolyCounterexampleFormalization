module

public import PolyCounterexample.Proof.TwoVariable.Readouts
public import PolyCounterexample.Proof.Algebra.IntegerCoefficients
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

/-- The first coordinate polynomial has integer coefficients. -/
theorem X_integer : HasIntegerCoefficients X := HasIntegerCoefficients.variable 0

/-- The second coordinate polynomial has integer coefficients. -/
theorem Y_integer : HasIntegerCoefficients Y := HasIntegerCoefficients.variable 1

/-- The polynomial `chi` has integer coefficients. -/
theorem chi_integer : HasIntegerCoefficients chi := by
  have hx : HasIntegerCoefficients ((4:ℚ) • X) := X_integer.nat_smul 4
  have h2 : HasIntegerCoefficients (2:Polynomial2) := HasIntegerCoefficients.intCast 2
  have h3 : HasIntegerCoefficients (3:Polynomial2) := HasIntegerCoefficients.intCast 3
  exact ((hx.mul (hx.sub HasIntegerCoefficients.one)).mul (hx.sub h2)).mul (hx.sub h3)

/-- Every one-sided path polynomial has integer coefficients. -/
theorem pathOne_integer (a : ℕ) : HasIntegerCoefficients (pathOne a) := by
  have hx : HasIntegerCoefficients ((4:ℚ) • X) := X_integer.nat_smul 4
  have hy : HasIntegerCoefficients ((2^16:ℚ) • Y) := by
    convert Y_integer.nat_smul 65536 using 1 <;> norm_num
  exact hy.mul (hx.pow a)

/-- Every two-sided path polynomial has integer coefficients. -/
theorem pathTwo_integer (a b : ℕ) : HasIntegerCoefficients (pathTwo a b) := by
  have h1 : HasIntegerCoefficients ((2^16:ℚ) • (pathOne a*Y)) := by
    convert ((pathOne_integer a).mul Y_integer).nat_smul 65536 using 1 <;> norm_num
  have h2 : HasIntegerCoefficients (((1:ℚ)^a+2^a+3^a) • (1:Polynomial2)) := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using
      (HasIntegerCoefficients.one : HasIntegerCoefficients (1:Polynomial2)).nat_smul (1^a+2^a+3^a)
  have hx : HasIntegerCoefficients ((4:ℚ) • X) := X_integer.nat_smul 4
  exact (h1.sub h2).mul (hx.pow b)

/-- Every path polynomial has integer coefficients. -/
theorem path_integer (i : Fin 8) : HasIntegerCoefficients (path i) := pathTwo_integer _ _

/-- Every cell polynomial has integer coefficients. -/
theorem cell_integer (i k : Fin 8) : HasIntegerCoefficients (cell i k) := by
  have h := (((path_integer i).mul Y_integer).mul (path_integer k).star).nat_smul (2^16)
  simpa only [cell,Nat.cast_pow,Nat.cast_ofNat] using h

/-- Every symbol readout has integer coefficients. -/
theorem symbolReadout_integer (u : Symbol) : HasIntegerCoefficients (symbolReadout u) := by
  fin_cases u <;> first | exact cell_integer _ _ | exact (cell_integer 0 6).add (cell_integer 6 0)

/-- Every formal readout has integer coefficients. -/
theorem formalReadout_integer (i : Fin 37) : HasIntegerCoefficients (formalReadout i) := by
  unfold formalReadout
  split
  · exact symbolReadout_integer _
  · split
    · exact (symbolReadout_integer _).star
    · exact symbolReadout_integer _

/-- Expresses three times the corner polynomial as an integer-coefficient combination. -/
theorem corner_scaled_three :
    (3:ℚ) • corner = 3-(22:ℚ) • X+(48:ℚ) • X^2-(32:ℚ) • X^3 := by
  simp only [corner,smul_smul]
  have h2 : (2:Polynomial2) = (2:ℚ) • (1:Polynomial2) := by simp [Algebra.smul_def,MonoidAlgebra.ofNat_def]
  have h3 : (3:Polynomial2) = (3:ℚ) • (1:Polynomial2) := by simp [Algebra.smul_def,MonoidAlgebra.ofNat_def]
  rw [h2,h3]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul,
    mul_one,one_mul,pow_succ,pow_zero,mul_assoc]
  module

/-- Three times the corner polynomial has integer coefficients. -/
theorem corner_three_integer : HasIntegerCoefficients ((3:ℚ) • corner) := by
  rw [corner_scaled_three]
  have h3 : HasIntegerCoefficients (3:Polynomial2) := HasIntegerCoefficients.intCast 3
  exact ((h3.sub (X_integer.nat_smul 22)).add ((X_integer.pow 2).nat_smul 48)).sub
    ((X_integer.pow 3).nat_smul 32)

end PolyCounterexample.TwoVariable
