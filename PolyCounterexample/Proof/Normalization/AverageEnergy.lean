module

public import PolyCounterexample.Proof.Normalization.ForwardAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

/-- Package the commutators with a unitary tuple into its weighted Hilbert-space differential. -/
def tupleDifferential (X : CMatrix d) : PiLp 2 (fun _ : Fin m => FiniteMatrixHilbert d) :=
  (Real.sqrt (lazyMarkovWeight m) : ℂ) • matrixKrausDifferential (fun j => (U j).val) X

theorem tupleDifferential_norm (X : CMatrix d) :
    ‖tupleDifferential U X‖ = Real.sqrt (matrixMarkovEnergy U X) := by
  have he : ‖tupleDifferential U X‖^2 = matrixMarkovEnergy U X := by
    rw [tupleDifferential, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (lazyMarkovWeight_nonneg m),
      matrixKrausDifferential_norm_sq, Spectral.matrixMarkovEnergy_eq_coordinate]
    rfl
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

theorem tupleDifferential_sub_sq (V : Fin m → UnitaryMatrix d) (X : CMatrix d) :
    ‖tupleDifferential U X - tupleDifferential V X‖^2 =
      lazyMarkovWeight m * ∑ j, hsNorm (((U j).val - (V j).val) * X - X * ((U j).val - (V j).val))^2 := by
  have he : tupleDifferential U X - tupleDifferential V X =
      (Real.sqrt (lazyMarkovWeight m) : ℂ) • matrixKrausDifferential (fun j => (U j).val - (V j).val) X := by
    rw [tupleDifferential, tupleDifferential, ← smul_sub]
    congr 1
    apply PiLp.ext
    intro j
    change finiteMatrixHilbertEquiv d _ - finiteMatrixHilbertEquiv d _ = finiteMatrixHilbertEquiv d _
    rw [← map_sub]
    congr 1
    noncomm_ring
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (lazyMarkovWeight_nonneg m), matrixKrausDifferential_norm_sq]

theorem energy_sqrt_tuple_perturb (V : Fin m → UnitaryMatrix d) {c : ℝ} (hc : 0 ≤ c)
    (hUV : ∀ j, hsNorm ((U j).val - (V j).val) ≤ c)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    |Real.sqrt (matrixMarkovEnergy U X) - Real.sqrt (matrixMarkovEnergy V X)| ≤ c := by
  have hdiff : ‖tupleDifferential U X - tupleDifferential V X‖ ≤ c := by
    apply (sq_le_sq₀ (norm_nonneg _) hc).mp
    rw [tupleDifferential_sub_sq]
    have hcomm (j : Fin m) :
        hsNorm (((U j).val - (V j).val) * X - X * ((U j).val - (V j).val)) ≤ 2 * c := by
      have htri := hsNorm_add_le (((U j).val - (V j).val) * X) (- (X * ((U j).val - (V j).val)))
      rw [hsNorm_neg, ← sub_eq_add_neg] at htri
      have h1 := (hsNorm_mul_le_right ((U j).val - (V j).val) X).trans
        ((mul_le_mul_of_nonneg_left hX (hsNorm_nonneg _)).trans (by simpa only [mul_one] using hUV j))
      have h2 := (hsNorm_mul_le_left X ((U j).val - (V j).val)).trans
        ((mul_le_mul_of_nonneg_right hX (hsNorm_nonneg _)).trans (by simpa only [one_mul] using hUV j))
      linarith
    have hsum : (∑ j, hsNorm (((U j).val - (V j).val) * X - X * ((U j).val - (V j).val))^2) ≤
        (m : ℝ) * (2 * c)^2 := by
      calc
        _ ≤ ∑ _j : Fin m, (2 * c)^2 := Finset.sum_le_sum (fun j _ =>
          (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mpr (hcomm j))
        _ = _ := by simp
    calc
      _ ≤ lazyMarkovWeight m * ((m : ℝ) * (2 * c)^2) :=
        mul_le_mul_of_nonneg_left hsum (lazyMarkovWeight_nonneg m)
      _ = c^2 := by rw [← mul_assoc, lazyMarkovWeight_mul_card]; ring
  rw [← tupleDifferential_norm U, ← tupleDifferential_norm V]
  exact (abs_norm_sub_norm_le _ _).trans hdiff

theorem conjugationMean_trace_pair (X : CMatrix d) :
    (normalizedTrace (star X * conjugationMean U X)).re =
      (m : ℝ)⁻¹ * ∑ j, (normalizedTrace (star X * matrixUnitaryConjugation (U j) X)).re := by
  rw [conjugationMean_apply, Matrix.mul_smul, normalizedTrace_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Matrix.mul_sum, normalizedTrace_sum, Complex.re_sum]

/-- Express Markov energy using the normalized-trace pairing with the conjugation mean. -/
theorem markov_energy_mean (X : CMatrix d) :
    matrixMarkovEnergy U X =
      (hsNorm X^2 - (normalizedTrace (star X * conjugationMean U X)).re) / 2 := by
  have he (j : Fin m) : hsNorm ((U j).val * X - X * (U j).val)^2 =
      2 * hsNorm X^2 - 2 * (normalizedTrace (star X * matrixUnitaryConjugation (U j) X)).re := by
    rw [← matrixUnitaryConjugation_sub_hsNorm, hsNorm_sub_comm, hsNorm_sub_sq_trace,
      matrixUnitaryConjugation_hsNorm]
    ring
  rw [Spectral.matrixMarkovEnergy_eq_coordinate, matrixCoordinateEnergy]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, conjugationMean_trace_pair]
  have hw : (m : ℝ)⁻¹ = 4 * lazyMarkovWeight m := by unfold lazyMarkovWeight; ring
  have hm := lazyMarkovWeight_mul_card m
  rw [hw]
  nlinarith

theorem hsNorm_add_sq_trace (X Y : CMatrix d) :
    hsNorm (X + Y)^2 = hsNorm X^2 + hsNorm Y^2 + 2 * (normalizedTrace (star X * Y)).re := by
  have h := hsNorm_sub_sq_trace X (-Y)
  have ht (Z : CMatrix d) : normalizedTrace (-Z) = -normalizedTrace Z := by simp [normalizedTrace, neg_div]
  simpa only [sub_neg_eq_add, hsNorm_neg, mul_neg, ht, Complex.neg_re, mul_neg, sub_neg_eq_add] using h

/-- The one-step dissipation estimate used in the finite mixing iteration. -/
theorem forwardAverage_dissipation (X : CMatrix d) :
    hsNorm (forwardAverage U X)^2 + matrixMarkovEnergy U X ≤ hsNorm X^2 := by
  rw [forwardAverage_apply, hsNorm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
    mul_pow, hsNorm_add_sq_trace, markov_energy_mean]
  have hn := conjugationMean_hsNorm_le U X
  have hs := (sq_le_sq₀ (hsNorm_nonneg (conjugationMean U X)) (hsNorm_nonneg X)).mpr hn
  nlinarith

end PolyCounterexample.Normalization
