module

public import PolyCounterexample.Proof.Rigidity.WordRoundingBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis

/-- Matrix sign rounding controls generator errors and every covered word residual. -/
theorem matrix_sign_rounding : MatrixSignRounding := by
  intro d N m _ A w hA hAnorm hcover
  dsimp only
  let ρ := roundingPenalty A w
  have hpen (k : Fin m) : 0 ≤ wordPenalty (evalWord A (w k)) :=
    wordPenalty_nonneg (evalWord_contraction A hAnorm (w k))
  have hρ : 0 ≤ ρ := Finset.sum_nonneg (fun k _ => hpen k)
  have hle (k : Fin m) : wordPenalty (evalWord A (w k)) ≤ ρ :=
    Finset.single_le_sum (fun j _ => hpen j) (Finset.mem_univ k)
  have hsign (j : Fin N) : hsNorm (A j-matrixSign (A j)) ≤ Real.sqrt (ρ/2) := by
    obtain ⟨k,hk⟩ := hcover j
    exact Real.le_sqrt_of_sq_le ((member_sign_error_sq A hA hAnorm (w k) j hk).trans
      (div_le_div_of_nonneg_right (hle k) (by norm_num)))
  have hres (k : Fin m) : hsNorm (1-evalWord A (w k)) ≤ Real.sqrt ρ :=
    Real.le_sqrt_of_sq_le ((residual_sq_le_penalty (evalWord_contraction A hAnorm (w k))).trans (hle k))
  refine ⟨hρ, fun j => matrixSign_symmetry (hA j), hsign, hres, ?_⟩
  intro L hL k
  have hp := evalWord_perturb A (fun j => matrixSign (A j)) hAnorm
    (fun j => matrixSign_norm (hA j)) (Real.sqrt_nonneg (ρ/2)) hsign (w k)
  have hp' : hsNorm (evalWord A (w k)-evalWord (fun j => matrixSign (A j)) (w k)) ≤
      L*Real.sqrt (ρ/2) := hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL k)) (Real.sqrt_nonneg _))
  have ht := hsNorm_add_le (1-evalWord A (w k))
    (evalWord A (w k)-evalWord (fun j => matrixSign (A j)) (w k))
  have he : (1-evalWord A (w k))+(evalWord A (w k)-evalWord (fun j => matrixSign (A j)) (w k)) =
      1-evalWord (fun j => matrixSign (A j)) (w k) := by abel
  rw [he] at ht
  have hsqrt := Real.sqrt_div hρ 2
  change hsNorm (1-evalWord (fun j => matrixSign (A j)) (w k)) ≤ (1+(L:ℝ)/Real.sqrt 2)*Real.sqrt ρ
  calc
    _ ≤ Real.sqrt ρ+L*Real.sqrt (ρ/2) := ht.trans (add_le_add (hres k) hp')
    _ = _ := by rw [hsqrt]; ring

end PolyCounterexample.Rounding
