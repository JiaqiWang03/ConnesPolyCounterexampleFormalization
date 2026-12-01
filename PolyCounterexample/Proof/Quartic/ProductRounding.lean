module

public import PolyCounterexample.Spec.QuarticRounding
public import PolyCounterexample.Proof.Quartic.SchattenFour
public import PolyCounterexample.Proof.Quartic.Evaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

theorem schattenFour_star (A : CMatrix d) : schattenFour (star A) = schattenFour A := by
  simp only [schattenFour,star_star,hsNorm_mul_star_eq_star_mul]

/-- Bound the two-norm error of a product using two- and four-norm input errors. -/
theorem product_rounding_error (A B U V : CMatrix d) {α : ℝ}
    (hU : matrixOpNorm U ≤ 1) (hV : matrixOpNorm V ≤ 1)
    (hA : hsNorm (A-U) ≤ α) (hB : hsNorm (B-V) ≤ α)
    (hA4 : schattenFour (A-U)^2 ≤ α) (hB4 : schattenFour (B-V)^2 ≤ α) :
    hsNorm (A*B-U*V) ≤ 3*α := by
  have he : A*B-U*V = (A-U)*V+U*(B-V)+(A-U)*(B-V) := by noncomm_ring
  have h1 := (hsNorm_right_contraction (A-U) V hV).trans hA
  have h2 : hsNorm (U*(B-V)) ≤ α := by
    exact (hsNorm_mul_le_left U (B-V)).trans (by nlinarith [hsNorm_nonneg (B-V)])
  have h3 : hsNorm ((A-U)*(B-V)) ≤ α := by
    have h := hsNorm_product_four (A-U) (B-V)
    nlinarith [sq_nonneg (schattenFour (A-U)-schattenFour (B-V))]
  rw [he]
  exact (hsNorm_add_le _ _).trans (by linarith [hsNorm_add_le ((A-U)*V) (U*(B-V))])

theorem dictionaryLetter_error (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (ys : Symbol → CMatrix d) {α : ℝ}
    (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-ys u) ≤ α)
    (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-ys u)^2 ≤ α) (l : Letter) :
    hsNorm (matrixLetter xs l-dictionaryLetter ys l) ≤ α ∧
    schattenFour (matrixLetter xs l-dictionaryLetter ys l)^2 ≤ α := by
  unfold matrixLetter letterPolynomial dictionaryLetter
  split
  · rw [evalGaussian_star xs hxs,← star_sub]
    simpa only [Matrix.star_eq_conjTranspose,hsNorm_conjTranspose] using
      (show hsNorm (star (evalGaussian xs (dictionary l.1)-ys l.1)) ≤ α ∧
        schattenFour (star (evalGaussian xs (dictionary l.1)-ys l.1))^2 ≤ α by
        rw [schattenFour_star]
        simpa only [Matrix.star_eq_conjTranspose,hsNorm_conjTranspose] using ⟨h2 l.1,h4 l.1⟩)
  · exact ⟨h2 l.1,h4 l.1⟩

theorem dictionaryShort_error (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)
    (ys : Symbol → CMatrix d) {α : ℝ} (hα : 0 ≤ α)
    (hn : ∀ u, matrixOpNorm (ys u) ≤ 1)
    (h2 : ∀ u, hsNorm (evalGaussian xs (dictionary u)-ys u) ≤ α)
    (h4 : ∀ u, schattenFour (evalGaussian xs (dictionary u)-ys u)^2 ≤ α) (w : ShortWord) :
    hsNorm (matrixShort xs w-dictionaryShort ys w) ≤ 3*α := by
  have hl (l : Letter) : matrixOpNorm (dictionaryLetter ys l) ≤ 1 := by
    unfold dictionaryLetter
    split
    · simpa only [matrixOpNorm,Matrix.star_eq_conjTranspose,Matrix.l2_opNorm_conjTranspose] using hn l.1
    · exact hn l.1
  cases w with
  | one a =>
    have h := (dictionaryLetter_error xs hxs ys h2 h4 a).1
    change hsNorm (matrixLetter xs a-dictionaryLetter ys a) ≤ _
    linarith
  | two a b =>
    change hsNorm (evalGaussian xs (letterPolynomial a*letterPolynomial b)-_) ≤ _
    rw [map_mul]
    exact product_rounding_error _ _ _ _ (hl a) (hl b)
      (dictionaryLetter_error xs hxs ys h2 h4 a).1 (dictionaryLetter_error xs hxs ys h2 h4 b).1
      (dictionaryLetter_error xs hxs ys h2 h4 a).2 (dictionaryLetter_error xs hxs ys h2 h4 b).2

end PolyCounterexample.Quartic
