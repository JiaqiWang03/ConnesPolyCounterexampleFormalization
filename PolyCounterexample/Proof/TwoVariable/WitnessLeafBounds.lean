module

public import PolyCounterexample.Proof.TwoVariable.WitnessPayload
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [NormedRing A] [NormOneClass A] [StarRing A] [NormedStarGroup A]
  [NormedAlgebra ℚ A]

/-- Bounds every entry of the witness payload by the dictionary contraction bound. -/
theorem witnessPayload_norm (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) (i j : Fin 8) :
    ‖witnessPayload ds i j‖ ≤ 1 := by
  have hh : ‖(1/2:ℚ) • ds 21‖ ≤ 1 := by
    rw [norm_smul]
    have hc : ‖(1/2:ℚ)‖ = (1/2:ℝ) := by norm_num [← Rat.norm_cast_real]
    rw [hc]
    linarith [hd 21]
  fin_cases i <;> fin_cases j
  · exact hd 15
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3
  · exact hd 4
  · exact hh
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖star (ds 0)‖ ≤ 1
    simpa only [norm_star] using hd 0
  · exact hd 16
  · exact hd 5
  · exact hd 6
  · exact hd 7
  · exact hd 8
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖star (ds 1)‖ ≤ 1
    simpa only [norm_star] using hd 1
  · change ‖star (ds 5)‖ ≤ 1
    simpa only [norm_star] using hd 5
  · exact hd 17
  · exact hd 9
  · exact hd 10
  · exact hd 11
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖star (ds 2)‖ ≤ 1
    simpa only [norm_star] using hd 2
  · change ‖star (ds 6)‖ ≤ 1
    simpa only [norm_star] using hd 6
  · change ‖star (ds 9)‖ ≤ 1
    simpa only [norm_star] using hd 9
  · exact hd 18
  · exact hd 12
  · exact hd 13
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖star (ds 3)‖ ≤ 1
    simpa only [norm_star] using hd 3
  · change ‖star (ds 7)‖ ≤ 1
    simpa only [norm_star] using hd 7
  · change ‖star (ds 10)‖ ≤ 1
    simpa only [norm_star] using hd 10
  · change ‖star (ds 12)‖ ≤ 1
    simpa only [norm_star] using hd 12
  · exact hd 19
  · exact hd 14
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖star (ds 4)‖ ≤ 1
    simpa only [norm_star] using hd 4
  · change ‖star (ds 8)‖ ≤ 1
    simpa only [norm_star] using hd 8
  · change ‖star (ds 11)‖ ≤ 1
    simpa only [norm_star] using hd 11
  · change ‖star (ds 13)‖ ≤ 1
    simpa only [norm_star] using hd 13
  · change ‖star (ds 14)‖ ≤ 1
    simpa only [norm_star] using hd 14
  · exact hd 20
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · exact hh
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp
  · change ‖(0:A)‖ ≤ 1
    simp

/-- Bounds the norm of each mapped interpolation-inverse entry. -/
theorem inverseOver_norm (i j : Fin 8) :
    ‖(inverseOver:Matrix (Fin 8) (Fin 8) A) i j‖ = |(interpolationInverse i j:ℝ)| := by
  change ‖algebraMap ℚ A (interpolationInverse i j)‖ = _
  have he : algebraMap ℚ A (interpolationInverse i j) = (interpolationInverse i j) • (1:A) := by
    rw [Algebra.smul_def,mul_one]
  rw [he,norm_smul,norm_one,mul_one,← Rat.norm_cast_real,Real.norm_eq_abs]

/-- Bounds each operator-norm row contribution of the interpolation inverse. -/
theorem inverseOver_row_bound (i : Fin 8) :
    (∑ j, ‖(inverseOver:Matrix (Fin 8) (Fin 8) A) i j‖) ≤ 30 := by
  simp only [inverseOver_norm]
  exact_mod_cast interpolation_inverse_row_bound i

/-- Bounds entries obtained by applying the interpolation inverse to the payload. -/
theorem inversePayload_entry_norm (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) (i j : Fin 8) :
    ‖(inverseOver (A := A)*witnessPayload ds) i j‖ ≤ 30 := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖(inverseOver:Matrix (Fin 8) (Fin 8) A) i k‖*‖witnessPayload ds k j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))
    _ ≤ ∑ k, ‖(inverseOver:Matrix (Fin 8) (Fin 8) A) i k‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact (mul_le_mul_of_nonneg_left (witnessPayload_norm ds hd k j) (norm_nonneg _)).trans (by simp)
    _ ≤ 30 := inverseOver_row_bound i

/-- Bounds every entry of the witness leaf block by the explicit interpolation estimate. -/
theorem witnessLeafBlock_entry_norm (ds : Symbol → A) (hd : ∀ u, ‖ds u‖ ≤ 1) (i j : Fin 8) :
    ‖witnessLeafBlock ds i j‖ ≤ 900 := by
  rw [witnessLeafBlock,Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖(inverseOver (A := A)*witnessPayload ds) i k‖*‖(inverseOver:Matrix (Fin 8) (Fin 8) A) j k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_mul_le _ _))
    _ ≤ ∑ k, 30*‖(inverseOver:Matrix (Fin 8) (Fin 8) A) j k‖ := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (inversePayload_entry_norm ds hd i k) (norm_nonneg _)
    _ = 30*(∑ k, ‖(inverseOver:Matrix (Fin 8) (Fin 8) A) j k‖) := by rw [Finset.mul_sum]
    _ ≤ 900 := by linarith [inverseOver_row_bound (A := A) j]

end PolyCounterexample.TwoVariable
