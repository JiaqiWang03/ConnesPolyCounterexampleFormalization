module

public import PolyCounterexample.Proof.Normalization.ScaleTransportBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open scoped Matrix.Norms.Frobenius in
/-- Increasing the rectangular Hilbert--Schmidt normalization denominator decreases the norm. -/
theorem rect_normalization_antitone {m d p q : ℕ} (hd : 0 < d) (hdm : d ≤ m)
    (X : Matrix (Fin p) (Fin q) ℂ) : rectHSNorm m X ≤ rectHSNorm d X := by
  apply div_le_div_of_nonneg_left (norm_nonneg _)
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr hdm)

/-- Finite equal-trace order argument, keeping the auxiliary dimension explicit. -/
theorem ordered_scale_distance {d k m : ℕ} [NeZero d]
    (F : Matrix (Fin m) (Fin d) ℂ) (G : Matrix (Fin m) (Fin k) ℂ)
    (hF : Fᴴ * F = 1) (hG : Gᴴ * G = 1)
    (hdm : d ≤ m) (hmd : (m : ℝ) / d ≤ 4)
    (a b : CMatrix d) (x y : CMatrix k)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (htrace : a.trace = b.trace)
    {ν : ℝ} (hν : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (ha : rectHSNorm d (matrixFrameLift F a - matrixFrameLift G x) ≤ 17 * ν)
    (hb : rectHSNorm d (matrixFrameLift F b - matrixFrameLift G y) ≤ 9 * ν) :
    hsNorm (a - b) ≤ 128 * Real.sqrt ν := by
  let e := rectHSNorm m (matrixFrameLift F a - matrixFrameLift G x) +
    rectHSNorm m (matrixFrameLift F b - matrixFrameLift G y)
  have he0 : 0 ≤ e := add_nonneg (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)
  have he : e ≤ 32 * ν := by
    have ha' := (rect_normalization_antitone (NeZero.pos d) hdm _).trans ha
    have hb' := (rect_normalization_antitone (NeZero.pos d) hdm _).trans hb
    dsimp only [e]
    linarith
  have hord := matrixFrame_ordered_equalTrace_distance F G hF hG a b x y hx hxy hy htrace
  change rectHSNorm m (a - b) ≤ e + Real.sqrt e at hord
  have hratio : Real.sqrt ((m : ℝ) / d) ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact hmd⟩
  have hs : Real.sqrt e ≤ 6 * Real.sqrt ν := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt he0, Real.sq_sqrt hν]
    nlinarith
  have hνs : ν ≤ Real.sqrt ν := Real.le_sqrt_self_iff.mpr hν₁
  have hbnd : hsNorm (a - b) ≤ 2 * (e + Real.sqrt e) := by
    rw [← rectHSNorm_eq_hsNorm, rectHSNorm_rescale (NeZero.pos d) ((NeZero.pos d).trans_le hdm)]
    exact (mul_le_mul_of_nonneg_left hord (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hratio (by positivity))
  have hsn := Real.sqrt_nonneg ν
  linarith

end PolyCounterexample.Normalization
