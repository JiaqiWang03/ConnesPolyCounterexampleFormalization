module

public import PolyCounterexample.Spec.FiniteOrderCorrection
public import PolyCounterexample.Proof.Rigidity.EquivariantRootRounding
public import ThomGame.Analysis.MatrixProjectionRankTrace
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ}

/-- Continuous functional calculus commutes with formation of the Gram matrix. -/
theorem matrix_cfc_gram (U : UnitaryMatrix d) (f : ℂ → ℂ) :
    cfc (fun z => star (f z)*f z) U.val = star (cfc f U.val)*cfc f U.val := by
  rw [cfc_mul _ _ U.val (U.val.finite_spectrum.continuousOn _) (U.val.finite_spectrum.continuousOn _), cfc_star]

/-- Equivariant root correction is bounded by the finite-order residual. -/
theorem matrix_root_correction_distance (U : UnitaryMatrix d) (n : ℕ) (hn : n = 3 ∨ n = 6) :
    hsNorm (U.val-cfc (equivariantRoot n) U.val) ≤ hsNorm (U.val^n-1) := by
  have hf (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ U.val) := U.val.finite_spectrum.continuousOn f
  have hleft : cfc (fun z : ℂ => z-equivariantRoot n z) U.val = U.val-cfc (equivariantRoot n) U.val := by
    rw [cfc_sub _ _ U.val (hf _) (hf _), cfc_id' ℂ U.val]
  have hright : cfc (fun z : ℂ => z^n-1) U.val = U.val^n-1 := by
    rw [cfc_sub _ _ U.val (hf _) (hf _), cfc_pow_id (R := ℂ) U.val n, cfc_const_one ℂ U.val]
  have horder : cfc (fun z : ℂ => star (z-equivariantRoot n z)*(z-equivariantRoot n z)) U.val ≤
      cfc (fun z : ℂ => star (z^n-1)*(z^n-1)) U.val := by
    apply cfc_mono _ (hf _) (hf _)
    intro z hz
    have he := (equivariantRoot_spec n hn z (spectrum.norm_eq_one_of_unitary U.prop hz)).2.2
    have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr he
    simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def,
      Complex.ofReal_re, Complex.ofReal_im, and_true] using hs
  rw [matrix_cfc_gram, matrix_cfc_gram, hleft, hright] at horder
  have ht := normalizedTrace_re_mono horder
  rw [normalizedTrace_gram, normalizedTrace_gram, Complex.ofReal_re, Complex.ofReal_re] at ht
  exact (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp ht

/-- Correct a unitary to exact order three or six while preserving reflection equivariance. -/
theorem finite_order_correction : FiniteOrderCorrection := by
  intro d _ U Q n hn hQ hQU
  have hf (f : ℂ → ℂ) : ContinuousOn f (spectrum ℂ U.val) := U.val.finite_spectrum.continuousOn f
  let V := cfc (equivariantRoot n) U.val
  have hV : V ∈ unitary (CMatrix d) := by
    apply (cfc_unitary_iff (equivariantRoot n) U.val (by infer_instance) (hf _)).mpr
    intro z hz
    have he := (equivariantRoot_spec n hn z (spectrum.norm_eq_one_of_unitary U.prop hz)).2.1
    simp only [Complex.star_def, Complex.conj_mul', he, Complex.ofReal_one, one_pow]
  let W : UnitaryMatrix d := ⟨V,hV⟩
  have hpow : V^n = 1 := by
    change cfc (equivariantRoot n) U.val ^ n = 1
    rw [← cfc_pow _ _ U.val (hf _)]
    have he : cfc (fun z : ℂ => equivariantRoot n z^n) U.val = cfc (fun _ : ℂ => 1) U.val := by
      apply cfc_congr
      intro z hz
      exact (equivariantRoot_spec n hn z (spectrum.norm_eq_one_of_unitary U.prop hz)).1
    rw [he, cfc_const_one ℂ U.val]
  have hQi : Q⁻¹ = Q := (eq_inv_of_mul_eq_one_left hQ).symm
  have hQstar : star Q.val = Q.val := congrArg Subtype.val hQi
  have hconj : Q.val*U.val*star Q.val = star U.val := by
    rw [hQstar]
    exact congrArg Subtype.val hQU
  have hVconj : Q.val*V*star Q.val = star V := by
    let φ := Unitary.conjStarAlgAut ℂ (CMatrix d) Q
    have hφ : IsStarNormal (φ U.val) := by
      change IsStarNormal (Q.val*U.val*star Q.val)
      rw [hconj]
      infer_instance
    have he := StarAlgHomClass.map_cfc (S := ℂ) φ (equivariantRoot n) U.val (hf _)
      (by fun_prop) (by infer_instance) hφ
    change Q.val*V*star Q.val = cfc (equivariantRoot n) (Q.val*U.val*star Q.val) at he
    rw [hconj, ← cfc_comp_star (equivariantRoot n) U.val ((U.val.finite_spectrum.image star).continuousOn _)] at he
    have hs : (fun z : ℂ => equivariantRoot n (star z)) = fun z => star (equivariantRoot n z) :=
      funext (equivariantRoot_star n)
    rw [hs, cfc_star] at he
    exact he
  refine ⟨W, ?_, ?_, ?_⟩
  · apply Subtype.ext
    exact hpow
  · apply Subtype.ext
    change Q.val*V*Q.val = star V
    simpa only [hQstar] using hVconj
  · change hsNorm (U.val-V) ≤ hsNorm (U.val^n-1)
    exact matrix_root_correction_distance U n hn

end PolyCounterexample.Rounding
