module

public import PolyCounterexample.Proof.Quartic.DefectTransfer
public import PolyCounterexample.Proof.Quartic.SchattenFour
public import ThomGame.Analysis.MatrixUnitaryCorrection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

theorem sqrt_deviation_square {t : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t-1)^2 ≤ |t-1| := by
  have hs := Real.sqrt_nonneg t
  have he := Real.sq_sqrt ht
  by_cases h : Real.sqrt t ≤ 1
  · rw [abs_of_nonpos (by nlinarith : t-1 ≤ 0)]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (by nlinarith : 0 ≤ t-1)]
    nlinarith

theorem matrixAbs_square_deviation {d : ℕ} [NeZero d] (X : CMatrix d) :
    hsNorm ((matrixRectAbs X-1)^2) ≤ hsNorm (Xᴴ*X-1) := by
  have hA := Matrix.posSemidef_conjTranspose_mul_self X
  have hB : Matrix.IsHermitian (1 : CMatrix d) := Matrix.isHermitian_one
  have he (j : Fin d) : hB.eigenvalues j = 1 := by
    have hm := hB.eigenvalues_mem_spectrum_real j
    simpa only [CFC.spectrum_one_eq (R := ℝ),Set.mem_singleton_iff] using hm
  have hb := rectHSNorm_cfc_intertwiner_le_of_spectral_bound d hA.isHermitian hB
    (fun t => (Real.sqrt t-1)^2) (fun _ => 0) (L := 1) zero_le_one
    (fun i j => by
      rw [he j,one_mul,sub_zero,abs_of_nonneg (sq_nonneg _)]
      exact sqrt_deviation_square (hA.eigenvalues_nonneg i)) (1 : CMatrix d)
  rw [cfc_pow (fun t : ℝ => Real.sqrt t-1) 2 _
      (Real.continuous_sqrt.sub continuous_const).continuousOn hA.isHermitian.isSelfAdjoint,
    cfc_sub Real.sqrt (fun _ => 1) (Xᴴ*X),
    cfc_const_one ℝ (Xᴴ*X) hA.isHermitian.isSelfAdjoint,cfc_const_zero ℝ] at hb
  simpa only [Matrix.mul_one,Matrix.one_mul,one_mul,sub_zero,
    matrixRectAbs,matrixSqrt_eq_real_cfc hA.nonneg,rectHSNorm_eq_hsNorm] using hb

/-- An actual completed polar unitary, with both normalized 2- and 4-norm
estimates, for an unrestricted matrix. -/
theorem exists_polar_rounding {d : ℕ} [NeZero d] (X : CMatrix d) :
    ∃ U : UnitaryMatrix d, hsNorm (X-U.val) ≤ gramDefect X ∧
      schattenFour (X-U.val)^2 ≤ gramDefect X := by
  obtain ⟨Z,hZi,hZf,hZX⟩ := exists_matrixPolar_completion
    (X := X) (IsStarProjection.one _) (IsStarProjection.one _) rfl (Matrix.mul_one X) (Matrix.one_mul X)
  let U : UnitaryMatrix d := ⟨Z,⟨hZi,hZf⟩⟩
  have hX : X = U.val*matrixRectAbs X := by
    change X = Z*matrixRectAbs X
    rw [← hZX,← Matrix.mul_assoc,hZf,Matrix.one_mul]
  have herr : X-U.val = U.val*(matrixRectAbs X-1) := by rw [mul_sub,mul_one,← hX]
  have hi : star U.val*U.val = 1 := hZi
  have hs : star (matrixRectAbs X) = matrixRectAbs X := (matrixRectAbs_isHermitian X).isSelfAdjoint.star_eq
  have hg : star (X-U.val)*(X-U.val) = (matrixRectAbs X-1)^2 := by
    rw [herr,star_mul]
    calc
      _ = star (matrixRectAbs X-1)*(star U.val*U.val)*(matrixRectAbs X-1) := by noncomm_ring
      _ = _ := by rw [hi,mul_one,star_sub,hs,star_one,pow_two]
  refine ⟨U,?_,?_⟩
  · rw [herr,hsNorm_unitary_mul]
    simpa only [gramDefect,Matrix.star_eq_conjTranspose,hsNorm_sub_comm] using matrixRectAbs_sub_one_le_gram X
  · rw [schattenFour_square,hg]
    simpa only [gramDefect,Matrix.star_eq_conjTranspose,hsNorm_sub_comm] using matrixAbs_square_deviation X

end PolyCounterexample.Quartic
