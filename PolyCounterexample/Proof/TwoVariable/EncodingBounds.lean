module

public import PolyCounterexample.Proof.TwoVariable.CoefficientBounds
public import PolyCounterexample.Proof.Quartic.FormalPresentation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

local instance : NormedStarGroup ℚ where
  norm_star_le x := by simp only [star_trivial,le_refl]

/-- Bounds the coefficient norm of an encoded word of length at most four. -/
theorem encodeWord_coefficient_bound (w : MultiWord 37) (hw : w.length ≤ 4) :
    coefficientNorm (encodeWord w) ≤ (2:ℝ)^428 := by
  have hletter (i : Fin 37) : coefficientNorm (formalReadout i*corner) ≤ (2:ℝ)^107 :=
    (coefficientNorm_mul_le _ _ (formalReadout_coefficient_bound i) corner_coefficient_bound).trans (by norm_num)
  have hprod (ws : List (Fin 37)) :
      coefficientNorm ((ws.map (fun i => formalReadout i*corner)).prod) ≤ ((2:ℝ)^107)^ws.length := by
    induction ws with
    | nil => simp [MonoidAlgebra.one_def]
    | cons i ws ih =>
      simpa only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,mul_comm] using
        coefficientNorm_mul_le _ _ (hletter i) ih
  unfold encodeWord
  split
  · exact corner_coefficient_bound.trans
      ((by norm_num : (35:ℝ) ≤ 2^6).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 6 ≤ 428)))
  · rw [FreeMonoid.lift_apply]
    refine (hprod w.toList).trans ?_
    change ((2:ℝ)^107)^w.length ≤ _
    calc
      _ ≤ ((2:ℝ)^107)^4 := pow_le_pow_right₀ (by norm_num) hw
      _ = (2:ℝ)^428 := by rw [← pow_mul]

/-- Bounds the coefficient norm of an encoded polynomial of degree at most four. -/
theorem encode_coefficient_bound (p : FormalPolynomial) (hp : MultiDegreeLE p 4) :
    coefficientNorm (encode p) ≤ coefficientNorm p*(2:ℝ)^428 := by
  classical
  unfold encode
  change coefficientNorm (∑ w ∈ p.coeff.support, (p.coeff w:ℚ) • encodeWord w) ≤ _
  refine (coefficientNorm_sum _ _).trans ?_
  unfold coefficientNorm
  rw [Finsupp.sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w hw
  have hc : ‖(p.coeff w:ℚ)‖ = ‖p.coeff w‖ := by
    rw [← Rat.norm_cast_real]
    norm_cast
  change coefficientNorm ((p.coeff w:ℚ) • encodeWord w) ≤ _
  rw [coefficientNorm_rat_smul,hc]
  exact mul_le_mul_of_nonneg_left (encodeWord_coefficient_bound w (hp w hw)) (norm_nonneg _)

/-- The polynomial `G` satisfies the stated explicit coefficient bound. -/
theorem G_coefficient_bound : coefficientNorm G ≤ (formalCoefficientBound:ℝ)*(2:ℝ)^428 := by
  have hp := (encode_coefficient_bound formalFFlat formalFFlat_degree).trans
    (mul_le_mul_of_nonneg_right formal_coefficient_bound (by positivity : (0:ℝ) ≤ 2^428))
  have hs := coefficientNorm_add (encode formalFFlat) (star (encode formalFFlat))
  rw [coefficientNorm_star] at hs
  change coefficientNorm ((1/2:ℚ) • (encode formalFFlat+star (encode formalFFlat))) ≤ _
  rw [coefficientNorm_rat_smul]
  have hc : ‖(1/2:ℚ)‖ = (1/2:ℝ) := by norm_num [← Rat.norm_cast_real]
  rw [hc]
  have hh := mul_le_mul_of_nonneg_left (hs.trans (add_le_add hp hp))
    (by norm_num : (0:ℝ) ≤ 1/2)
  convert hh using 1 <;> ring

/-- The displacement constant `K` is positive. -/
theorem K_pos : 0 < K := mul_pos (by positivity) formalCoefficientBound_pos

/-- The coefficient norm of `G` is bounded by the displacement constant `K`. -/
theorem G_displacement_constant : 2*48*coefficientNorm G ≤ (K:ℝ) := by
  have hc : 0 ≤ (formalCoefficientBound:ℝ) := le_of_lt (by exact_mod_cast formalCoefficientBound_pos)
  have h := mul_le_mul_of_nonneg_left G_coefficient_bound (by norm_num : (0:ℝ) ≤ 2*48)
  refine h.trans ?_
  simp only [K,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have he : (2:ℝ)^440 = 2^12*2^428 := by rw [← pow_add]
  rw [he]
  calc
    _ ≤ 2^12*((formalCoefficientBound:ℝ)*2^428) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hc (by positivity))
    _ = _ := by ring

end PolyCounterexample.TwoVariable
