module

public import PolyCounterexample.Spec.QuarticEnergy
public import PolyCounterexample.Proof.Quartic.Evaluation
public import PolyCounterexample.Proof.Quartic.Polynomial
public import PolyCounterexample.Proof.Quartic.Majorant
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

theorem trace_zsmul_real (n : ℤ) (A : CMatrix d) : (τ (n • A)).re = (n : ℝ)*(τ A).re := by
  rw [← Int.cast_smul_eq_zsmul ℂ,normalizedTrace_smul]
  simp [Complex.mul_re]

theorem trace_eval_list_sum (xs : Fin 37 → CMatrix d) (ps : List Polynomial37) :
    (τ (evalGaussian xs ps.sum)).re = (ps.map (fun p => (τ (evalGaussian xs p)).re)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.sum_cons,map_add,normalizedTrace_add,Complex.add_re,List.map_cons,ih]

variable (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)

include hxs in
theorem trace_eval_hermitian_square (p : Polynomial37) (hp : star p = p) :
    (τ (evalGaussian xs (p^2))).re = hsNorm (evalGaussian xs p)^2 := by
  have he : star (evalGaussian xs p) = evalGaussian xs p := by rw [← evalGaussian_star xs hxs,hp]
  have h := normalizedTrace_gram (evalGaussian xs p)
  rw [he] at h
  simpa only [map_pow,pow_two,map_mul,Complex.ofReal_re] using congrArg Complex.re h

include hxs in
theorem norm14_trace_energy (w : ShortWord) :
    (τ (evalGaussian xs (norm14 w))).re = 14*hsNorm (matrixShort xs w)^2+balanceEnergy xs w := by
  cases w with
  | one a =>
    simp only [norm14,map_zsmul,trace_zsmul_real,map_mul,evalGaussian_star xs hxs,
      normalizedTrace_gram,Complex.ofReal_re,balanceEnergy,matrixShort,shortPolynomial]
    norm_num
  | two a b =>
    have h := product_majorant_identity (matrixLetter xs a) (matrixLetter xs b)
    simp only [productMajorant,normalizedTrace_sub,normalizedTrace_smul,normalizedTrace_add,
      normalizedTrace_gram,Complex.ofReal_re,Complex.sub_re,Complex.mul_re,Complex.add_re] at h
    norm_num at h
    simp only [norm14,map_zsmul,trace_zsmul_real,map_add,map_pow,map_mul,evalGaussian_star xs hxs,
      normalizedTrace_add,Complex.add_re,balanceEnergy,matrixShort,shortPolynomial,map_mul]
    change 7*((τ ((star (matrixLetter xs a)*matrixLetter xs a)^2)).re+
      (τ ((star (matrixLetter xs b)*matrixLetter xs b)^2)).re) = _
    dsimp only [matrixLetter] at h ⊢
    linarith

include hxs in
theorem majorant14_trace_energy (LR : ShortWord × ShortWord) :
    (τ (evalGaussian xs (majorant14 LR))).re = residualEnergy xs LR := by
  have hcross : (τ (star (matrixShort xs LR.2)*matrixShort xs LR.1)).re =
      (τ (star (matrixShort xs LR.1)*matrixShort xs LR.2)).re := by
    have h := normalizedTrace_star (star (matrixShort xs LR.1)*matrixShort xs LR.2)
    simpa only [star_mul,star_star,Complex.star_def,Complex.conj_re] using congrArg Complex.re h
  have hnorm := hsNorm_sub_sq (matrixShort xs LR.1) (matrixShort xs LR.2)
  simp only [majorant14,map_sub,map_add,map_zsmul,map_mul,evalGaussian_star xs hxs,
    normalizedTrace_sub,normalizedTrace_add,Complex.sub_re,Complex.add_re,trace_zsmul_real,
    norm14_trace_energy xs hxs]
  change 14*hsNorm (matrixShort xs LR.1)^2+balanceEnergy xs LR.1+
    (14*hsNorm (matrixShort xs LR.2)^2+balanceEnergy xs LR.2)-
    14*((τ (star (matrixShort xs LR.1)*matrixShort xs LR.2)).re+
        (τ (star (matrixShort xs LR.2)*matrixShort xs LR.1)).re) = _
  rw [hcross]
  unfold residualEnergy
  linarith

include hxs in
/-- The trace of `q14` is exactly the explicit sum of residual and unitarity energies. -/
theorem q14_trace_energy : (τ (evalGaussian xs q14)).re = quarticEnergy xs := by
  have hunit (u : Symbol) : star (1-star (dictionary u)*dictionary u) = 1-star (dictionary u)*dictionary u := by
    simp only [star_sub,star_one,star_mul,star_star]
  have hsz : star (1-dictionary D.sz^2) = 1-dictionary D.sz^2 := by
    simp only [star_sub,star_one,star_pow,star_dictionary_sz]
  simp only [q14,map_add,map_zsmul,normalizedTrace_add,Complex.add_re,trace_zsmul_real,
    trace_eval_list_sum,List.map_map,Function.comp_def,majorant14_trace_energy xs hxs,
    trace_eval_hermitian_square xs hxs selectorPolynomial selectorPolynomial_hermitian,
    trace_eval_hermitian_square xs hxs _ (hunit _),trace_eval_hermitian_square xs hxs _ hsz]
  simp only [quarticEnergy,map_sub,map_one,map_mul,map_pow,evalGaussian_star xs hxs]
  norm_num

theorem balanceEnergy_nonnegative (w : ShortWord) : 0 ≤ balanceEnergy xs w := by
  cases w <;> simp only [balanceEnergy] <;> positivity

theorem residualEnergy_nonnegative (LR : ShortWord × ShortWord) : 0 ≤ residualEnergy xs LR := by
  unfold residualEnergy
  positivity [balanceEnergy_nonnegative xs LR.1,balanceEnergy_nonnegative xs LR.2]

theorem quarticEnergy_nonnegative : 0 ≤ quarticEnergy xs := by
  unfold quarticEnergy
  have hres : 0 ≤ (quadraticEquations.map (residualEnergy xs)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨LR,_,rfl⟩ := List.mem_map.mp ha
    exact residualEnergy_nonnegative xs LR
  have hunit : 0 ≤ (penalizedSymbols.map (fun u => hsNorm (1-star (evalGaussian xs (dictionary u))*
      evalGaussian xs (dictionary u))^2)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    positivity
  positivity

include hxs in
/-- The normalized quartic penalty is nonnegative for selfadjoint coordinates. -/
theorem quarticRho_nonnegative : 0 ≤ quarticRho xs := by
  rw [quarticRho,q14_trace_energy xs hxs]
  exact div_nonneg (quarticEnergy_nonnegative xs) (by norm_num)

end PolyCounterexample.Quartic
