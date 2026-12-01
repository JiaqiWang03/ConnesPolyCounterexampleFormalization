module

public import PolyCounterexample.Proof.Quartic.ProductRounding
public import PolyCounterexample.Proof.Quartic.Coordinates
public import PolyCounterexample.Proof.Quartic.DefectGraph
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

theorem symmetricGram_error (Z : CMatrix d) :
    hsNorm ((1/2 : ℂ) • (star Z*Z+Z*star Z)-1) ≤ gramDefect Z := by
  have he : (1/2 : ℂ) • (star Z*Z+Z*star Z)-1 =
      (1/2 : ℂ) • ((star Z*Z-1)+(Z*star Z-1)) := by module
  have h1 : hsNorm (star Z*Z-1) = gramDefect Z := by rw [gramDefect,hsNorm_sub_comm]
  have h2 : hsNorm (Z*star Z-1) = gramDefect Z := by
    simpa only [gramDefect,star_star,hsNorm_sub_comm] using gramDefect_star Z
  rw [he,hsNorm_smul]
  norm_num
  linarith [hsNorm_add_le (star Z*Z-1) (Z*star Z-1)]

theorem raw_selector_identity (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    evalGaussian xs selectorPolynomial =
      unitarySelector (evalGaussian xs (dictionary D.z)) (evalGaussian xs (dictionary D.sz))-
        (3 : ℂ) • ((1/2 : ℂ) •
          (star (evalGaussian xs (dictionary D.z))*evalGaussian xs (dictionary D.z)+
           evalGaussian xs (dictionary D.z)*star (evalGaussian xs (dictionary D.z)))-1) := by
  have hz : evalGaussian xs (dictionary D.z) = xs 2+Complex.I • xs 3 :=
    evalGaussian_complexCoordinate xs 2 3
  have hs : evalGaussian xs (dictionary D.sz) = xs 34 := evalGaussian_T xs 34
  have hr : realCoordinate (evalGaussian xs (dictionary D.z)) = xs 2 := by
    rw [hz,realCoordinate,star_add,star_smul,hxs 2,hxs 3]
    norm_num
    module
  have hi : imaginaryCoordinate (evalGaussian xs (dictionary D.z)) = xs 3 := by
    rw [hz,imaginaryCoordinate,star_add,star_smul,hxs 2,hxs 3]
    norm_num
    module_nf
    norm_num [Complex.I_sq]
  rw [← selector_coordinate_identity,hr,hi,hs]
  simp only [selectorPolynomial,map_sub,map_add,map_pow,map_zsmul,evalGaussian_T]
  simp only [← Int.cast_smul_eq_zsmul ℂ]
  norm_num

theorem raw_original_selector_bound (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j) :
    hsNorm (unitarySelector (evalGaussian xs (dictionary D.z)) (evalGaussian xs (dictionary D.sz))) ≤
      16*Real.sqrt (quarticRho xs) := by
  have he := raw_selector_identity xs hxs
  have h : unitarySelector (evalGaussian xs (dictionary D.z)) (evalGaussian xs (dictionary D.sz)) =
      evalGaussian xs selectorPolynomial+(3 : ℂ) • ((1/2 : ℂ) •
        (star (evalGaussian xs (dictionary D.z))*evalGaussian xs (dictionary D.z)+
          evalGaussian xs (dictionary D.z)*star (evalGaussian xs (dictionary D.z)))-1) := by
    rw [he]
    abel
  have hc : Real.sqrt (7/13 : ℝ) ≤ 1 := (Real.sqrt_le_one).mpr (by norm_num)
  have hb := symmetricGram_error (evalGaussian xs (dictionary D.z))
  have hg := dictionary_gram_bound xs hxs D.z
  have hr := rawSelector_bound xs hxs
  rw [h]
  apply (hsNorm_add_le _ _).trans
  rw [hsNorm_smul]
  rw [show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
  nlinarith [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (quarticRho xs))]

theorem selector_rounding_error (Z S U V : CMatrix d) {α : ℝ}
    (hU : matrixOpNorm U ≤ 1)
    (hZ : hsNorm (Z-U) ≤ α) (hS : hsNorm (S-V) ≤ α)
    (hZ4 : schattenFour (Z-U)^2 ≤ α) :
    hsNorm (unitarySelector Z S-unitarySelector U V) ≤ 21*α := by
  have hq : hsNorm (Z^2-U^2) ≤ 3*α := by
    simpa only [pow_two] using product_rounding_error Z Z U U hU hU hZ hZ hZ4 hZ4
  have hqs : hsNorm ((star Z)^2-(star U)^2) ≤ 3*α := by
    rw [← star_pow,← star_pow,← star_sub,Matrix.star_eq_conjTranspose,hsNorm_conjTranspose]
    exact hq
  have hzs : hsNorm (star Z-star U) ≤ α := by
    rw [← star_sub,Matrix.star_eq_conjTranspose,hsNorm_conjTranspose]
    exact hZ
  have he : unitarySelector Z S-unitarySelector U V =
      (2 : ℂ) • (Z^2-U^2)+(2 : ℂ) • ((star Z)^2-(star U)^2)+
      (2 : ℂ) • (Z-U)+(2 : ℂ) • (star Z-star U)+(5 : ℂ) • (V-S) := by
    unfold unitarySelector
    module
  rw [he]
  have h1 := hsNorm_add_le ((2 : ℂ) • (Z^2-U^2)) ((2 : ℂ) • ((star Z)^2-(star U)^2))
  have h2 := hsNorm_add_le ((2 : ℂ) • (Z^2-U^2)+(2 : ℂ) • ((star Z)^2-(star U)^2)) ((2 : ℂ) • (Z-U))
  have h3 := hsNorm_add_le ((2 : ℂ) • (Z^2-U^2)+(2 : ℂ) • ((star Z)^2-(star U)^2)+
    (2 : ℂ) • (Z-U)) ((2 : ℂ) • (star Z-star U))
  have h4 := hsNorm_add_le ((2 : ℂ) • (Z^2-U^2)+(2 : ℂ) • ((star Z)^2-(star U)^2)+
    (2 : ℂ) • (Z-U)+(2 : ℂ) • (star Z-star U)) ((5 : ℂ) • (V-S))
  simp only [hsNorm_smul] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  rw [hsNorm_sub_comm V S] at h4
  linarith

end PolyCounterexample.Quartic
