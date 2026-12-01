module

public import PolyCounterexample.Proof.Quartic.SignRounding
public import PolyCounterexample.Proof.Quartic.Coordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis Rounding
variable {d : ℕ} [NeZero d]

theorem unitary_real_imaginary_squares (U : UnitaryMatrix d) :
    (realCoordinate U.val)^2+(imaginaryCoordinate U.val)^2 = 1 := by
  have he : (realCoordinate U.val)^2+(imaginaryCoordinate U.val)^2 =
      (1/2 : ℂ) • (star U.val*U.val+U.val*star U.val) := by
    simp only [realCoordinate,imaginaryCoordinate,pow_two,smul_mul_assoc,mul_smul_comm,
      smul_smul,add_mul,mul_add,sub_mul,mul_sub]
    module_nf
    norm_num [Complex.I_sq]
  rw [he,U.prop.1,U.prop.2]
  module

theorem unitary_imaginary_norm (U : UnitaryMatrix d) : matrixOpNorm (imaginaryCoordinate U.val) ≤ 1 := by
  have ht := matrixOpNorm_add_le U.val (-star U.val)
  rw [matrixOpNorm_neg,matrixOpNorm_star,← sub_eq_add_neg] at ht
  have hu := matrixOpNorm_unitary_le U
  rw [imaginaryCoordinate,matrixOpNorm_smul]
  rw [show ‖(-Complex.I/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
  linarith

/-- The actual sign of Re(U) is within the antisymmetric defect of U. -/
theorem unitary_sign_real_bound (U : UnitaryMatrix d) :
    hsNorm (U.val-matrixSign (realCoordinate U.val)) ≤ hsNorm (U.val-star U.val) := by
  let R := realCoordinate U.val
  let I := imaginaryCoordinate U.val
  have hR : star R = R := realCoordinate_star U.val
  have he := unitary_real_imaginary_squares U
  change R^2+I^2 = 1 at he
  have hgram : gramDefect R = hsNorm (I^2) := by
    unfold gramDefect
    rw [hR,← pow_two,← he]
    congr 1
    abel
  have hsign := (matrixSign_gram_bounds (show Matrix.IsHermitian R from hR)).1
  rw [hgram] at hsign
  have hi : hsNorm (I^2) ≤ hsNorm I := by
    rw [pow_two]
    exact hsNorm_right_contraction I I (unitary_imaginary_norm U)
  have him : hsNorm I = (1/2 : ℝ)*hsNorm (U.val-star U.val) := by
    change hsNorm (imaginaryCoordinate U.val) = _
    rw [imaginaryCoordinate,hsNorm_smul]
    rw [show ‖(-Complex.I/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
  have hur : hsNorm (U.val-R) = (1/2 : ℝ)*hsNorm (U.val-star U.val) := by
    have hr : U.val-R = (1/2 : ℂ) • (U.val-star U.val) := by dsimp only [R,realCoordinate]; module
    rw [hr,hsNorm_smul]
    rw [show ‖(1/2 : ℂ)‖ = (1/2 : ℝ) by norm_num]
  have ht := hsNorm_add_le (U.val-R) (R-matrixSign R)
  rw [sub_add_sub_cancel,hur] at ht
  rw [him] at hi
  change hsNorm (U.val-matrixSign R) ≤ _
  linarith

theorem exists_unitary_symmetry_near (U : UnitaryMatrix d) :
    ∃ S : UnitaryMatrix d, S*S = 1 ∧ unitaryDist U S ≤ unitaryDist U U⁻¹ := by
  have hR : Matrix.IsHermitian (realCoordinate U.val) := realCoordinate_star U.val
  have hs := matrixSign_symmetry hR
  let S : UnitaryMatrix d := ⟨matrixSign (realCoordinate U.val),by
    constructor <;> simpa only [hs.1] using hs.2⟩
  refine ⟨S,?_,?_⟩
  · apply Subtype.ext
    exact hs.2
  · exact unitary_sign_real_bound U

/-- Make Q U Q = U⁻¹ exact while fixing the symmetry Q, with error constant one. -/
theorem exists_reversal_correction (U Q : UnitaryMatrix d) (hQ : Q*Q = 1) :
    ∃ V : UnitaryMatrix d, Q*V*Q = V⁻¹ ∧
      unitaryDist U V ≤ unitaryDist (Q*U) (U⁻¹*Q) := by
  obtain ⟨S,hS,hnear⟩ := exists_unitary_symmetry_near (U*Q)
  have hQi : Q⁻¹ = Q := (eq_inv_of_mul_eq_one_left hQ).symm
  have hSi : S⁻¹ = S := (eq_inv_of_mul_eq_one_left hS).symm
  have hQc (x : UnitaryMatrix d) : Q*(Q*x) = x := by rw [← mul_assoc,hQ,one_mul]
  refine ⟨S*Q,?_,?_⟩
  · simp only [mul_inv_rev,hQi,hSi,mul_assoc,hQ,mul_one]
  · have he1 : unitaryDist U (S*Q) = unitaryDist (U*Q) S := by
      have h := unitaryDist_mul_right U (S*Q) Q
      simpa only [mul_assoc,hQ,mul_one] using h.symm
    have he2 : unitaryDist (U*Q) (U*Q)⁻¹ = unitaryDist (Q*U) (U⁻¹*Q) := by
      calc
        _ = unitaryDist (Q*(U*Q)*Q) (Q*(U*Q)⁻¹*Q) := by
          rw [unitaryDist_mul_right,unitaryDist_mul_left]
        _ = _ := by simp only [mul_inv_rev,hQi,mul_assoc,hQ,hQc,mul_one]
    rw [he1]
    exact hnear.trans_eq he2

end PolyCounterexample.Quartic
