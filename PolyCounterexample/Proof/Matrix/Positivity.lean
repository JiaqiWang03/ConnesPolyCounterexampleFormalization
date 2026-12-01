module

public import PolyCounterexample.Proof.Matrix.PositivityTrace
public import PolyCounterexample.Proof.Rigidity.SmallPenaltySignal
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open scoped ComplexOrder

/-- A supplied 98-relation reflection estimate gives the matrix trace lower bound. -/
theorem matrix_positive_of_reflection_estimate98 (hReflection : ReflectionEstimate98) :
    MatrixPositive := by
  intro d hd xs hsa hnorm
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  by_cases hlarge : 4 ≤ (M:ℝ)*totalPenalty xs
  · exact (show (3/4:ℝ) ≤ 1 by norm_num).trans (f_trace_ge_one_of_large_penalty hd xs hsa hnorm hlarge)
  · let A : Fin 6 → ThomGame.Analysis.CMatrix d := fun j => (matrixEquiv d).symm (xs j)
    have hA (j : Fin 6) : Matrix.IsHermitian (A j) :=
      (matrixEquiv d).injective (hsa j).star_eq
    have hAnorm (j : Fin 6) : ThomGame.Analysis.matrixOpNorm (A j) ≤ 1 := by
      rw [← matrixEquiv_norm]
      simpa only [A, StarAlgEquiv.apply_symm_apply] using hnorm j
    have hsmall : (M:ℝ)*Rounding.roundingPenalty A (fun i => retainedPenalty i) < 4 := by
      rw [← totalPenalty_matrixEquiv hd A]
      simpa only [A, StarAlgEquiv.apply_symm_apply] using lt_of_not_ge hlarge
    have hs := Rounding.small_penalty_signal_lower_of_reflection_estimate98
      hReflection A hA hAnorm hsmall
    rw [← matrixEquiv_word_trace A omega] at hs
    have hs' : (3/4:ℝ) ≤ -1+2*(normalizedTrace (FreeMonoid.lift xs omega)).re := by
      simpa only [A, StarAlgEquiv.apply_symm_apply] using hs
    rw [polynomial_trace_identity hd xs hsa]
    exact hs'.trans (le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast M_pos.le)
      (totalPenalty_nonneg hd xs hnorm)))

/-- Theorem 5.10: the fixed polynomial has trace at least 3/4 in every positive dimension. -/
theorem matrix_positive : MatrixPositive :=
  matrix_positive_of_reflection_estimate98 Rigidity.reflection_estimate98

end PolyCounterexample
