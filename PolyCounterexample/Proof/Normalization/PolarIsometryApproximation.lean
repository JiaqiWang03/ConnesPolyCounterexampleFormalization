module

public import ThomGame.Analysis.MatrixPolarExactIntertwining
public import ThomGame.Analysis.MatrixPolarCompletionDistance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {m d : ℕ}

/-- The normalized real trace of a product of positive matrices is nonnegative. -/
theorem traceReal_mul_nonneg (r : ℕ) (A B : CMatrix d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ matrixTraceReal r (A * B) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  rw [← mul_assoc, matrixTraceReal_mul_comm r (A * star C) C, ← mul_assoc]
  exact matrixTraceReal_nonneg r (star_right_conjugate_nonneg hA C)

/-- The trace pairing with an isometry is at most the sum of singular values. -/
theorem polar_trace_pairing_le (r : ℕ) (T V : Matrix (Fin m) (Fin d) ℂ)
    (hV : Vᴴ * V = 1) :
    matrixTraceReal r (Tᴴ * V) ≤ matrixTraceReal r (matrixRectAbs T) := by
  let W := matrixRectPolar T
  let A := matrixRectAbs T
  have hW : IsStarProjection (Wᴴ * W) := matrixRectPolar_initial_projection T
  have hp : 0 ≤ (W - V)ᴴ * (W - V) + (1 - Wᴴ * W) :=
    add_nonneg (Matrix.posSemidef_conjTranspose_mul_self _).nonneg hW.one_sub.nonneg
  have he : (W - V)ᴴ * (W - V) + (1 - Wᴴ * W) =
      (1 + 1 : CMatrix d) - Wᴴ * V - Vᴴ * W := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hV]
    abel
  rw [he] at hp
  have hcross : matrixTraceReal r (A * (Vᴴ * W)) = matrixTraceReal r (A * (Wᴴ * V)) := by
    rw [matrixTraceReal_mul_comm r A (Vᴴ * W), ← matrixTraceReal_conjTranspose r]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (matrixRectAbs_isHermitian T).eq, A, Matrix.mul_assoc]
  have hpair : A * (Wᴴ * V) = Tᴴ * V := by
    have ht := congrArg Matrix.conjTranspose (matrixRectPolar_mul_abs T)
    simp only [Matrix.conjTranspose_mul, (matrixRectAbs_isHermitian T).eq] at ht
    rw [← Matrix.mul_assoc, ht]
  have ht := traceReal_mul_nonneg r A _ (matrixRectAbs_nonneg T) hp
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, matrixTraceReal_sub,
    matrixTraceReal_add, hcross, hpair] at ht
  linarith

/-- The polar factor is no farther from T than any isometry is. -/
theorem polar_residual_le_isometry (r : ℕ) (T V : Matrix (Fin m) (Fin d) ℂ)
    (hV : Vᴴ * V = 1) :
    rectHSNorm r (matrixRectPolar T - T) ≤ rectHSNorm r (T - V) := by
  have hq := matrixTraceReal_mono r (matrixRectPolar_initial_projection T).le_one
  have ht := polar_trace_pairing_le r T V hV
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [rectHSNorm_sub_sq, rectHSNorm_sub_sq, hV, matrixRectPolar_adjoint_mul]
  linarith

/-- The rectangular polar approximation bound used in Corollary 4.4. -/
theorem polar_isometry_distance (r : ℕ) (T V : Matrix (Fin m) (Fin d) ℂ)
    (hV : Vᴴ * V = 1) :
    rectHSNorm r (matrixRectPolar T - V) ≤ 2 * rectHSNorm r (T - V) := by
  have h := rectHSNorm_add_le r (matrixRectPolar T - T) (T - V)
  rw [sub_add_sub_cancel] at h
  linarith [polar_residual_le_isometry r T V hV]

end PolyCounterexample.Normalization
