module

public import PolyCounterexample.Spec.IntegerSpectral
public import PolyCounterexample.Proof.Spectral.IntegerMatrixEstimate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis ThomGame.Word IntegerRelations
open scoped BigOperators Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Identify the integer Laplacian with twenty-four times the Markov defect. -/
theorem integerLaplacian_eq_scaled_defect (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    integerLaplacian U y = (24 : ℂ) • (y - lazyHilbertAverage U y) := by
  simp only [integerLaplacian, lazyHilbertAverage_apply, lazyMarkovWeight]
  norm_num
  module

theorem hilbert_defect_form (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    (inner ℂ y ((y - lazyHilbertAverage U y) -
      lazyHilbertAverage U (y - lazyHilbertAverage U y) -
      (1 / 144 : ℂ) • (y - lazyHilbertAverage U y))).re =
      ‖y - lazyHilbertAverage U y‖ ^ 2 - (1 / 144 : ℝ) *
        (inner ℂ y (y - lazyHilbertAverage U y)).re := by
  have hs := lazyHilbertAverage_symmetric U y (y - lazyHilbertAverage U y)
  change inner ℂ (lazyHilbertAverage U y) (y - lazyHilbertAverage U y) =
    inner ℂ y (lazyHilbertAverage U (y - lazyHilbertAverage U y)) at hs
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) (y - lazyHilbertAverage U y)
  change (inner ℂ (y - lazyHilbertAverage U y) (y - lazyHilbertAverage U y)).re = _ at hn
  rw [inner_sub_left, Complex.sub_re, hs] at hn
  have hscalar (z : ℂ) : ((1 / 144 : ℂ) * z).re = (1 / 144 : ℝ) * z.re := by
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    ring
  rw [inner_sub_right, Complex.sub_re, inner_smul_right, hscalar,
    inner_sub_right, Complex.sub_re, hn]

variable {d : ℕ} [NeZero d]

theorem integerMarkovDefect_hilbert (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) :
    finiteMatrixHilbertEquiv d (integerMarkovDefect U X) =
      finiteMatrixHilbertEquiv d X -
        lazyHilbertAverage (conjugationTuple U) (finiteMatrixHilbertEquiv d X) := by
  change finiteMatrixHilbertEquiv d (X - matrixLazyMarkov U X) = _
  rw [map_sub, matrixLazyMarkov_hilbert]
  rfl

/-- The paper's spectral constant 26, obtained from the independently
reconstructed rational certificate and its checked weighted path lengths. -/
theorem integer_spectral_estimate : IntegerSpectralEstimate := by
  intro d _ U ε hε hrel X hX
  let V := conjugationTuple U
  let y := finiteMatrixHilbertEquiv d X
  have hc := integer_matrix_laplacian_estimate U X hX ε hε hrel
  change -2000 * ε ≤ ‖integerLaplacian V y‖ ^ 2 - (1 / 6 : ℝ) * generatorEnergy V y at hc
  rw [integerLaplacian_eq_scaled_defect, norm_smul] at hc
  rw [show ‖(24 : ℂ)‖ = (24 : ℝ) by norm_num] at hc
  have he := lazyHilbertAverage_energy V y
  change (inner ℂ y (y - lazyHilbertAverage V y)).re =
    lazyMarkovWeight 6 * generatorEnergy V y at he
  rw [show lazyMarkovWeight 6 = (1 / 24 : ℝ) by norm_num [lazyMarkovWeight]] at he
  have hf := hilbert_defect_form V y
  have htrace : (normalizedTrace (star X *
      (integerMarkovDefect U (integerMarkovDefect U X) -
        (1 / 144 : ℂ) • integerMarkovDefect U X))).re =
      (inner ℂ y ((y - lazyHilbertAverage V y) -
        lazyHilbertAverage V (y - lazyHilbertAverage V y) -
        (1 / 144 : ℂ) • (y - lazyHilbertAverage V y))).re := by
    rw [← finiteMatrixHilbert_inner, map_sub, map_smul,
      integerMarkovDefect_hilbert, integerMarkovDefect_hilbert]
  rw [htrace, hf]
  nlinarith

end PolyCounterexample.Spectral
