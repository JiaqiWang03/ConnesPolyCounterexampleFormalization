module

public import PolyCounterexample.Proof.Normalization.RelativeIntertwiner
public import ThomGame.Analysis.RectangularOperatorBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m d k n : ℕ}

theorem rect_mul_partial_le (r : ℕ) (X : Matrix (Fin n) (Fin d) ℂ)
    {U : Matrix (Fin d) (Fin m) ℂ} (hU : IsStarProjection (Uᴴ * U)) :
    rectHSNorm r (X * U) ≤ rectHSNorm r X :=
  (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
    (rectHSNorm_mul_sq_le_of_partialIsometry r X hU)

theorem rect_partial_mul_le (r : ℕ) {U : Matrix (Fin m) (Fin d) ℂ}
    (hU : IsStarProjection (Uᴴ * U)) (X : Matrix (Fin d) (Fin n) ℂ) :
    rectHSNorm r (U * X) ≤ rectHSNorm r X := by
  have h := rect_mul_partial_le r Xᴴ (U := Uᴴ) (by
    simpa only [Matrix.conjTranspose_conjTranspose] using matrixPartialIsometry_final_projection hU)
  simpa only [← Matrix.conjTranspose_mul, rectHSNorm_conjTranspose] using h

theorem partial_sandwich_distance (r : ℕ) (U V : Matrix (Fin m) (Fin d) ℂ)
    (hU : IsStarProjection (Uᴴ * U)) (hV : IsStarProjection (Vᴴ * V))
    (x : CMatrix d) (hx : matrixOpNorm x ≤ 1) :
    rectHSNorm r (U * x * Uᴴ - V * x * Vᴴ) ≤ 2 * rectHSNorm r (U - V) := by
  change ‖x‖ ≤ 1 at hx
  have hUs : IsStarProjection ((Uᴴ)ᴴ * Uᴴ) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using matrixPartialIsometry_final_projection hU
  have h₁ : rectHSNorm r ((U - V) * x * Uᴴ) ≤ rectHSNorm r (U - V) :=
    (rect_mul_partial_le r _ hUs).trans ((rectHSNorm_mul_le_right r _ x).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (rectHSNorm_nonneg r (U - V))))
  have h₂ : rectHSNorm r (V * (x * (Uᴴ - Vᴴ))) ≤ rectHSNorm r (U - V) := by
    apply (rect_partial_mul_le r hV _).trans
    apply (rectHSNorm_mul_le_left r x _).trans
    simpa only [one_mul, ← Matrix.conjTranspose_sub, rectHSNorm_conjTranspose] using
      mul_le_mul_of_nonneg_right hx (rectHSNorm_nonneg r (Uᴴ - Vᴴ))
  have he : (U - V) * x * Uᴴ + V * (x * (Uᴴ - Vᴴ)) = U * x * Uᴴ - V * x * Vᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have h := rectHSNorm_add_le r ((U - V) * x * Uᴴ) (V * (x * (Uᴴ - Vᴴ)))
  rw [he] at h
  linarith

theorem partial_final_mass_bound [NeZero d] (W : Matrix (Fin k) (Fin d) ℂ)
    (hW : IsStarProjection (Wᴴ * W)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hr : (k : ℝ) - W.rank ≤ τ^2 * d) :
    rectHSNorm d (1 - W * Wᴴ) ≤ τ := by
  have hQ := (matrixPartialIsometry_final_projection hW).one_sub
  have htrace : rectHSNorm d (1 - W * Wᴴ)^2 = ((1 - W * Wᴴ).rank : ℝ) / d := by
    rw [← matrixTraceReal_gram, hQ.isSelfAdjoint.isHermitian.eq, hQ.isIdempotentElem.eq,
      matrixTraceReal_projection_rank d hQ]
  have hrank := matrixProjection_rank_one_sub_add (matrixPartialIsometry_final_projection hW)
  rw [Matrix.rank_self_mul_conjTranspose, Fintype.card_fin] at hrank
  have he : ((1 - W * Wᴴ).rank : ℝ) + W.rank = k := by exact_mod_cast hrank
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hτ).mp
  rw [htrace]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos d))).mpr
  linarith

/-- Transport through an exact partial-isometry intertwiner, with explicit lost-range mass. -/
theorem relative_transport_bound (F : Matrix (Fin m) (Fin k) ℂ)
    (V : Matrix (Fin m) (Fin d) ℂ) (W : Matrix (Fin k) (Fin d) ℂ)
    (hF : Fᴴ * F = 1) (hV : Vᴴ * V = 1) (hW : IsStarProjection (Wᴴ * W))
    (x : CMatrix d) (y : CMatrix k) (hx : matrixOpNorm x ≤ 1) (hy : matrixOpNorm y ≤ 1)
    (hxy : y * W = W * x) :
    rectHSNorm d (F * y * Fᴴ - V * x * Vᴴ) ≤
      rectHSNorm d (1 - W * Wᴴ) + 2 * rectHSNorm d (F * W - V) := by
  change ‖y‖ ≤ 1 at hy
  have he : y - W * x * Wᴴ = y * (1 - W * Wᴴ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hxy]
  have h₁ : rectHSNorm d (F * (y - W * x * Wᴴ) * Fᴴ) ≤ rectHSNorm d (1 - W * Wᴴ) := by
    rw [rectHSNorm_mul_frame_adjoint d hF, rectHSNorm_frame_mul d hF, he]
    exact (rectHSNorm_mul_le_left d y _).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hy (rectHSNorm_nonneg d _))
  have hU : IsStarProjection ((F * W)ᴴ * (F * W)) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Fᴴ F W, hF, Matrix.one_mul] using hW
  have h₂ := partial_sandwich_distance d (F * W) V hU
    (by rw [hV]; exact IsStarProjection.one _) x hx
  have heq : F * (y - W * x * Wᴴ) * Fᴴ + ((F * W) * x * (F * W)ᴴ - V * x * Vᴴ) =
      F * y * Fᴴ - V * x * Vᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    abel
  have ht := rectHSNorm_add_le d (F * (y - W * x * Wᴴ) * Fᴴ)
    ((F * W) * x * (F * W)ᴴ - V * x * Vᴴ)
  rw [heq] at ht
  linarith

end PolyCounterexample.Normalization
