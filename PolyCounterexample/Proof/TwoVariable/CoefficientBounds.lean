module

public import PolyCounterexample.Proof.TwoVariable.IntegralReadouts
public import PolyCounterexample.Proof.Algebra.CoefficientStar
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

local instance : NormedStarGroup ℚ where
  norm_star_le x := by simp only [star_trivial,le_refl]

/-- Rational scalar multiplication scales the coefficient norm by the absolute scalar value. -/
theorem coefficientNorm_rat_smul (c : ℚ) (p : Polynomial2) :
    coefficientNorm (c • p) = ‖c‖*coefficientNorm p := by
  classical
  unfold coefficientNorm
  rw [MonoidAlgebra.coeff_smul,
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply,Finsupp.sum,Finset.mul_sum,smul_eq_mul,norm_mul]

/-- A coefficient bound transforms predictably under rational scalar multiplication. -/
theorem coefficientNorm_rat_smul_le (c : ℚ) (p : Polynomial2) {a b : ℝ}
    (hc : ‖c‖ ≤ a) (hp : coefficientNorm p ≤ b) : coefficientNorm (c • p) ≤ a*b := by
  rw [coefficientNorm_rat_smul]
  exact mul_le_mul hc hp (coefficientNorm_nonneg p) ((norm_nonneg c).trans hc)

/-- The first coordinate polynomial has coefficient norm one. -/
@[simp] theorem coefficientNorm_X : coefficientNorm X = 1 := coefficientNorm_variable _

/-- The second coordinate polynomial has coefficient norm one. -/
@[simp] theorem coefficientNorm_Y : coefficientNorm Y = 1 := coefficientNorm_variable _

/-- The corner polynomial has coefficient norm at most 35. -/
theorem corner_coefficient_bound : coefficientNorm corner ≤ 35 := by
  have hx : coefficientNorm X ≤ 1 := le_of_eq coefficientNorm_X
  have h2 := coefficientNorm_pow_le X hx 2
  have h3 := coefficientNorm_pow_le X hx 3
  have h22 : coefficientNorm ((22:ℚ) • X) ≤ 22 := by
    simpa only [mul_one] using coefficientNorm_rat_smul_le 22 X (a := 22) (by norm_num [← Rat.norm_cast_real]) hx
  have h48 : coefficientNorm ((48:ℚ) • X^2) ≤ 48 := by
    simpa only [one_pow,mul_one] using coefficientNorm_rat_smul_le 48 (X^2) (a := 48)
      (by norm_num [← Rat.norm_cast_real]) h2
  have h32 : coefficientNorm ((32:ℚ) • X^3) ≤ 32 := by
    simpa only [one_pow,mul_one] using coefficientNorm_rat_smul_le 32 (X^3) (a := 32)
      (by norm_num [← Rat.norm_cast_real]) h3
  have hc : coefficientNorm (3:Polynomial2) = 3 := by
    rw [MonoidAlgebra.ofNat_def,coefficientNorm_single]
    norm_num [← Rat.norm_cast_real]
  have ha := coefficientNorm_sub (3:Polynomial2) ((22:ℚ) • X)
  have hb := coefficientNorm_add (3-(22:ℚ) • X) ((48:ℚ) • X^2)
  have hd := coefficientNorm_sub (3-(22:ℚ) • X+(48:ℚ) • X^2) ((32:ℚ) • X^3)
  have he := congrArg coefficientNorm corner_scaled_three
  rw [coefficientNorm_rat_smul] at he
  have hn : ‖(3:ℚ)‖ = (3:ℝ) := by norm_num [← Rat.norm_cast_real]
  rw [hn] at he
  linarith

/-- Bounds the coefficient norm of a one-sided path polynomial. -/
theorem pathOne_coefficient_bound (a : ℕ) (ha : a ≤ 2) : coefficientNorm (pathOne a) ≤ (2:ℝ)^21 := by
  have hy : coefficientNorm ((2^16:ℚ) • Y) ≤ (2:ℝ)^16 := by
    simpa only [mul_one] using coefficientNorm_rat_smul_le (2^16) Y (a := (2:ℝ)^16)
      (by norm_num [← Rat.norm_cast_real]) (le_of_eq coefficientNorm_Y)
  have hx : coefficientNorm ((4:ℚ) • X) ≤ 4 := by
    simpa only [mul_one] using coefficientNorm_rat_smul_le 4 X (a := 4)
      (by norm_num [← Rat.norm_cast_real]) (le_of_eq coefficientNorm_X)
  have hp := coefficientNorm_pow_le _ hx a
  have hb : (4:ℝ)^a ≤ 16 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ha
    norm_num at h
    exact h
  have h := coefficientNorm_mul_le _ _ hy (hp.trans hb)
  exact h.trans (by norm_num)

/-- Bounds the coefficient norm of a two-sided path polynomial. -/
theorem pathTwo_coefficient_bound (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    coefficientNorm (pathTwo a b) ≤ (2:ℝ)^42 := by
  have hmul : coefficientNorm (pathOne a*Y) ≤ (2:ℝ)^21 := by
    simpa only [mul_one] using coefficientNorm_mul_le _ _ (pathOne_coefficient_bound a ha) (le_of_eq coefficientNorm_Y)
  have hscale := coefficientNorm_rat_smul_le (2^16) (pathOne a*Y) (a := (2:ℝ)^16)
    (by norm_num [← Rat.norm_cast_real]) hmul
  have hconst : ‖((1:ℚ)^a+2^a+3^a)‖ ≤ 14 := by
    interval_cases a <;> norm_num [← Rat.norm_cast_real]
  have hone : coefficientNorm (1:Polynomial2) ≤ 1 := by simp [MonoidAlgebra.one_def]
  have hc := coefficientNorm_rat_smul_le ((1:ℚ)^a+2^a+3^a) (1:Polynomial2) hconst hone
  have hs := coefficientNorm_sub ((2^16:ℚ) • (pathOne a*Y)) (((1:ℚ)^a+2^a+3^a) • (1:Polynomial2))
  have hsub : coefficientNorm ((2^16:ℚ) • (pathOne a*Y)-((1:ℚ)^a+2^a+3^a) • (1:Polynomial2)) ≤
      (2:ℝ)^37+14 := (hs.trans (add_le_add hscale hc)).trans (by norm_num)
  have hx : coefficientNorm ((4:ℚ) • X) ≤ 4 := by
    simpa only [mul_one] using coefficientNorm_rat_smul_le 4 X (a := 4)
      (by norm_num [← Rat.norm_cast_real]) (le_of_eq coefficientNorm_X)
  have hp := coefficientNorm_pow_le _ hx b
  have hb4 : (4:ℝ)^b ≤ 16 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hb
    norm_num at h
    exact h
  have h := coefficientNorm_mul_le _ _ hsub (hp.trans hb4)
  exact h.trans (by norm_num)

/-- Every path polynomial has coefficient norm at most `2^42`. -/
theorem path_coefficient_bound (i : Fin 8) : coefficientNorm (path i) ≤ (2:ℝ)^42 :=
  pathTwo_coefficient_bound _ _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

/-- Every cell polynomial has coefficient norm at most `2^100`. -/
theorem cell_coefficient_bound (i k : Fin 8) : coefficientNorm (cell i k) ≤ (2:ℝ)^100 := by
  have hstar : coefficientNorm (star (path k)) ≤ (2:ℝ)^42 := by
    rw [coefficientNorm_star]
    exact path_coefficient_bound k
  have h := coefficientNorm_mul_le _ _
    (coefficientNorm_mul_le _ _ (path_coefficient_bound i) (le_of_eq coefficientNorm_Y)) hstar
  have hs := coefficientNorm_rat_smul_le (2^16) _ (a := (2:ℝ)^16)
    (by norm_num [← Rat.norm_cast_real]) h
  exact hs.trans (by norm_num)

/-- Every symbol readout has coefficient norm at most `2^101`. -/
theorem symbolReadout_coefficient_bound (u : Symbol) : coefficientNorm (symbolReadout u) ≤ (2:ℝ)^101 := by
  have hc (i k : Fin 8) : coefficientNorm (cell i k) ≤ (2:ℝ)^101 :=
    (cell_coefficient_bound i k).trans (by norm_num)
  have hj : coefficientNorm (cell 0 6+cell 6 0) ≤ (2:ℝ)^101 := by
    have h := coefficientNorm_add (cell 0 6) (cell 6 0)
    have h1 := cell_coefficient_bound 0 6
    have h2 := cell_coefficient_bound 6 0
    exact (h.trans (add_le_add h1 h2)).trans (by norm_num)
  fin_cases u
  · exact hc 0 1
  · exact hc 0 2
  · exact hc 0 3
  · exact hc 0 4
  · exact hc 0 5
  · exact hc 1 2
  · exact hc 1 3
  · exact hc 1 4
  · exact hc 1 5
  · exact hc 2 3
  · exact hc 2 4
  · exact hc 2 5
  · exact hc 3 4
  · exact hc 3 5
  · exact hc 4 5
  · exact hc 0 0
  · exact hc 1 1
  · exact hc 2 2
  · exact hc 3 3
  · exact hc 4 4
  · exact hc 5 5
  · exact hj

/-- Every formal readout has coefficient norm at most `2^101`. -/
theorem formalReadout_coefficient_bound (i : Fin 37) : coefficientNorm (formalReadout i) ≤ (2:ℝ)^101 := by
  unfold formalReadout
  split
  · exact symbolReadout_coefficient_bound _
  · split
    · rw [coefficientNorm_star]
      exact symbolReadout_coefficient_bound _
    · exact symbolReadout_coefficient_bound _

end PolyCounterexample.TwoVariable
