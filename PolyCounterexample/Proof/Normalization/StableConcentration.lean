module

public import PolyCounterexample.Proof.Normalization.ScaleTransportBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {d : ℕ} [NeZero d] {A E C : StarSubalgebra ℂ (CMatrix d)} {ν : ℝ}

open scoped Matrix.Norms.Frobenius in
theorem rect_norm_neg {p q : ℕ} (r : ℕ) (X : Matrix (Fin p) (Fin q) ℂ) :
    rectHSNorm r (-X) = rectHSNorm r X := by simp [rectHSNorm]

/-- The two stable frames lift the identity to within `4 * ν` of each other. -/
theorem stable_identity_distance (S : MatrixThomSpectralData A E C ν) (hν : 0 ≤ ν) :
    rectHSNorm d (matrixFrameLift S.stableSourceFrame 1 - matrixFrameLift S.stableTargetFrame 1) ≤ 4 * ν := by
  have hmass {k : ℕ} (Q : CMatrix k) (hQ : IsStarProjection Q)
      (ht : matrixTraceReal d (1 - Q) ≤ 4 * ν^2) : rectHSNorm d (1 - Q) ≤ 2 * ν := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    rw [← matrixTraceReal_gram, hQ.one_sub.isSelfAdjoint.isHermitian.eq, hQ.one_sub.isIdempotentElem.eq]
    nlinarith
  have hi := hmass (S.cutPolarᴴ * S.cutPolar) S.cutPolar_partialIsometry.1
    (S.cutPolar_complement_trace_bounds.1.trans (by nlinarith [sq_nonneg ν]))
  have hf := hmass (S.cutPolar * S.cutPolarᴴ) S.cutPolar_partialIsometry.2
    S.cutPolar_complement_trace_bounds.2
  have he : matrixFrameLift S.stableSourceFrame 1 - matrixFrameLift S.stableTargetFrame 1 =
      matrixFrameLift S.stableSourceFrame (1 - S.cutPolarᴴ * S.cutPolar) -
        matrixFrameLift S.stableTargetFrame (1 - S.cutPolar * S.cutPolarᴴ) := by
    rw [matrixFrameLift_sub, matrixFrameLift_sub]
    have hcommon := matrixStableFrames_common_support S.cutPolar S.cutPolar_partialIsometry.1
    change matrixFrameLift S.stableSourceFrame (S.cutPolarᴴ * S.cutPolar) =
      matrixFrameLift S.stableTargetFrame (S.cutPolar * S.cutPolarᴴ) at hcommon
    rw [hcommon]
    abel
  rw [he]
  have h := rectHSNorm_add_le d (matrixFrameLift S.stableSourceFrame (1 - S.cutPolarᴴ * S.cutPolar))
    (-matrixFrameLift S.stableTargetFrame (1 - S.cutPolar * S.cutPolarᴴ))
  rw [← sub_eq_add_neg, rect_norm_neg, matrixFrameLift_hsNorm d S.stableSourceFrame_initial,
    matrixFrameLift_hsNorm d S.stableTargetFrame_initial] at h
  linarith

/-- Transfer concentration around one half from the source matrix to the stable target frame. -/
theorem stable_half_concentration (S : MatrixThomSpectralData A E C ν) (hν : 0 ≤ ν)
    (a : CMatrix d) (y : CMatrix S.cut.rank) {e σ : ℝ}
    (he : rectHSNorm d (matrixFrameLift S.stableSourceFrame a - matrixFrameLift S.stableTargetFrame y) ≤ e)
    (ha : hsNorm (a - (1/2 : ℂ) • 1) ≤ σ) :
    rectHSNorm d (y - (1/2 : ℂ) • 1) ≤ e + σ + 2 * ν := by
  let F := S.stableSourceFrame
  let G := S.stableTargetFrame
  have hid : matrixFrameLift G (y - (1/2 : ℂ) • 1) =
      -(matrixFrameLift F a - matrixFrameLift G y) + matrixFrameLift F (a - (1/2 : ℂ) • 1) +
        (1/2 : ℂ) • (matrixFrameLift F 1 - matrixFrameLift G 1) := by
    simp only [matrixFrameLift_sub, matrixFrameLift_smul, smul_sub]
    abel
  have ht₁ := rectHSNorm_add_le d
    (-(matrixFrameLift F a - matrixFrameLift G y)) (matrixFrameLift F (a - (1/2 : ℂ) • 1))
  have ht₂ := rectHSNorm_add_le d
    (-(matrixFrameLift F a - matrixFrameLift G y) + matrixFrameLift F (a - (1/2 : ℂ) • 1))
    ((1/2 : ℂ) • (matrixFrameLift F 1 - matrixFrameLift G 1))
  rw [rect_norm_neg, matrixFrameLift_hsNorm d S.stableSourceFrame_initial] at ht₁
  rw [rectHSNorm_smul] at ht₂
  norm_num only [norm_div, norm_one, Complex.norm_ofNat] at ht₂
  rw [← matrixFrameLift_hsNorm d S.stableTargetFrame_initial, hid]
  have hgap := stable_identity_distance S hν
  change rectHSNorm d (matrixFrameLift F 1 - matrixFrameLift G 1) ≤ 4 * ν at hgap
  change rectHSNorm d (a - (1/2 : ℂ) • 1) ≤ σ at ha
  linarith

end PolyCounterexample.Normalization
