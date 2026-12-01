module

public import ThomGame.Analysis.MatrixThomScaleConcentration
public import ThomGame.Analysis.MatrixThomReverseTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {A E C : StarSubalgebra ℂ (CMatrix d)} {ν : ℝ}

/-- Corollary 4.6, with the corrected transforms measured using the original denominator d. -/
theorem relative_reverse_inclusion (S : MatrixThomSpectralData A E C ν)
    (P : MatrixSubalgebraStarBlocks E)
    (R : MatrixSubalgebraStarBlocks (StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))))
    (hCE : C ≤ E) (F : MatrixSubalgebraStarBlocks C) (s : Fin F.count → ℝ)
    (hs : ∀ i, 0 < s i) (hν : 0 ≤ ν) (hν₁ : ν ≤ 1/8) (hEA : MatrixNearInclusion E A ν)
    {t : ℝ} (ht : 0 ≤ t)
    (hsource : rectHSNorm d
      (matrixBoundedScale (S.retainedSourceScale P) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1) ≤ t)
    (htarget : rectHSNorm d
      (matrixBoundedScale (S.retainedTargetScale R) (S.commonPositiveScalar hCE F s) - (1/2 : ℂ) • 1) ≤ t) :
    MatrixNearInclusion A E (64 * ν + 8 * Real.sqrt t) := by
  have hk : 0 < S.cut.rank := S.cut_rank_pos hν (by linarith)
  letI : NeZero S.cut.rank := ⟨ne_of_gt hk⟩
  let c := S.retainedScaleConcentration P R hCE F s
  let q := Real.sqrt ((S.cut.rank : ℝ) / d)
  have hc : 0 ≤ c := S.retainedScaleConcentration_nonneg P R hCE F s
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq₂ : q ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hr := (abs_le.mp S.dimension_error).2
    nlinarith
  have hsum : q * c ≤ 2 * t := by
    rw [rectHSNorm_rescale (NeZero.pos d) hk] at hsource htarget
    dsimp only [c, MatrixThomSpectralData.retainedScaleConcentration, q]
    rw [mul_add]
    linarith
  have hbound : q * (4 * Real.sqrt c) ≤ 8 * Real.sqrt t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt ht]
    have hm := mul_le_mul_of_nonneg_left hsum hq
    have hn := mul_le_mul_of_nonneg_right hq₂ (show 0 ≤ 2 * t by positivity)
    nlinarith
  have hrev := matrixThom_reverseInclusion_center_near S P R hCE F s hs
  have htransfer := S.reverse_nearInclusion_transfer hν hEA hrev
  have htwo : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm := mul_le_mul_of_nonneg_right htwo hν
  intro x hx hxn
  obtain ⟨y, hy, hxy⟩ := htransfer x hx hxn
  refine ⟨y, hy, hxy.trans ?_⟩
  change (8 + 3 * Real.sqrt 2) * ν + q * (4 * Real.sqrt c) ≤ _
  linarith

end PolyCounterexample.Normalization
