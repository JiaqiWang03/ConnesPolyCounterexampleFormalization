module

public import PolyCounterexample.Proof.TwoVariable.CompressionTrace
public import PolyCounterexample.Proof.TwoVariable.MatrixRounding
public import ThomGame.Analysis.MatrixProjectionFinFrame
public import ThomGame.Analysis.MatrixProjectionRankBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis Matrix Quartic
variable {d : ℕ}
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- Encoded words vanish in the exact-corner model when the corner projection vanishes. -/
theorem encodeWord_zero_corner (A B : CMatrix d) (hP : evalPair A B corner = 0) (w : MultiWord 37) :
    evalPair A B (encodeWord w) = 0 := by
  rw [evalPair_encodeWord,hP]
  cases hw : w.toList with
  | nil => simp
  | cons i ws => simp

/-- Encoding annihilates every formal polynomial in the exact-corner model. -/
theorem encode_zero_corner (A B : CMatrix d) (hP : evalPair A B corner = 0) (p : FormalPolynomial) :
    evalPair A B (encode p) = 0 := by
  classical
  change evalPair A B (∑ w ∈ p.coeff.support, (p.coeff w:ℚ) • encodeWord w) = 0
  simp only [map_sum,map_smul,encodeWord_zero_corner A B hP,smul_zero,Finset.sum_const_zero]

/-- The encoded polynomial `G` is nonnegative in the exact-corner matrix model. -/
theorem G_exact_nonnegative [NeZero d] (A B : CMatrix d) (hA : star A = A) (hB : star B = B)
    (hχ : evalPair A B chi = 0) : 0 ≤ (τ (evalPair A B G)).re := by
  have hP := exact_corner_projection (show Matrix.IsHermitian A from hA) B hχ
  rw [G_trace_real A B hA hB]
  by_cases hzero : evalPair A B corner = 0
  · rw [encode_zero_corner A B hzero,ThomGame.Analysis.normalizedTrace_zero]
    exact le_refl _
  · let r := (evalPair A B corner).rank
    letI : NeZero r := ⟨ne_of_gt (matrixProjection_rank_pos hP hzero)⟩
    let F := matrixProjectionFinFrame hP
    have hi : Fᴴ*F = 1 := matrixProjectionFinFrame_initial hP
    have hf : F*Fᴴ = evalPair A B corner := matrixProjectionFinFrame_final hP
    have h := formalFFlat_matrix_positive (compressedSymbols A B F)
      (compressedSymbols_selfadjoint A B F hA hB)
    rw [encode_trace_frame A B F hi hf.symm hA hB]
    have hscale : 0 ≤ (r:ℝ)/d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hre : ((r:ℂ)/d).re = (r:ℝ)/d := by simp
    have him : ((r:ℂ)/d).im = 0 := by simp
    rw [Complex.mul_re,hre,him,zero_mul,sub_zero]
    exact mul_nonneg hscale (le_trans (by norm_num) h)

end PolyCounterexample.TwoVariable
