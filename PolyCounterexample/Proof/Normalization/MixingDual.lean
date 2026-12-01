module

public import PolyCounterexample.Proof.Normalization.FiniteMixing
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Spec.SectionFour
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Blueprint Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- The normalized-trace adjoint of the forward average is the average of the inverse tuple. -/
theorem conjugationMean_pairing (V : Fin m → UnitaryMatrix d) (X Y : CMatrix d) :
    normalizedTrace (star (conjugationMean V X) * Y) =
      normalizedTrace (star X * conjugationMean (fun j ↦ (V j)⁻¹) Y) := by
  rw [conjugationMean_apply, conjugationMean_apply, star_smul, star_sum]
  simp only [Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
    normalizedTrace_smul, Finset.sum_mul, Matrix.mul_sum, normalizedTrace_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ ↦ matrixUnitaryConjugation_pairing (V j) X Y)

/-- The normalized-trace adjoint of the forward average uses the inverse tuple. -/
theorem forwardAverage_pairing (V : Fin m → UnitaryMatrix d) (X Y : CMatrix d) :
    normalizedTrace (star (forwardAverage V X) * Y) =
      normalizedTrace (star X * forwardAverage (fun j ↦ (V j)⁻¹) Y) := by
  rw [forwardAverage_apply, forwardAverage_apply, star_smul, star_add]
  simp only [Complex.star_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    normalizedTrace_add, normalizedTrace_smul]
  rw [conjugationMean_pairing]
  norm_num [Complex.star_def, map_ofNat]

/-- The defect of a forward average has operator norm at most that of its input. -/
theorem forwardAverage_defect_opNorm_le (V : Fin m → UnitaryMatrix d) (X : CMatrix d) :
    matrixOpNorm (X - forwardAverage V X) ≤ matrixOpNorm X := by
  have he : X - forwardAverage V X = (1 / 2 : ℂ) • (X - conjugationMean V X) := by
    rw [forwardAverage_apply]
    module
  rw [he, matrixOpNorm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
  have htri : matrixOpNorm (X - conjugationMean V X) ≤
      matrixOpNorm X + matrixOpNorm (conjugationMean V X) := by
    simpa only [sub_eq_add_neg, matrixOpNorm_neg] using
      matrixOpNorm_add_le X (-conjugationMean V X)
  have hc := conjugationMean_opNorm_le V X
  linarith

/-- Hilbert-space contractivity controls the squared norm of either defect by the Markov energy. -/
theorem forwardAverage_defect_sq_le_energy (V : Fin m → UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (X - forwardAverage V X) ^ 2 ≤ matrixMarkovEnergy V X := by
  have hpair : (normalizedTrace (star X * forwardAverage V X)).re =
      (hsNorm X ^ 2 + (normalizedTrace (star X * conjugationMean V X)).re) / 2 := by
    rw [forwardAverage_apply, mul_smul_comm, normalizedTrace_smul, mul_add, normalizedTrace_add,
      normalizedTrace_gram]
    norm_num [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
    ring
  rw [hsNorm_sub_sq_trace, hpair]
  have hd := forwardAverage_dissipation V X
  rw [markov_energy_mean] at hd ⊢
  nlinarith

/-- The squared filtered adjoint-defect bound from `lem:onesidedmixing`. -/
theorem mixingDual_adjoint_defect_sq_le (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (hr : 0 ≤ r)
    (hin : MatrixSpectralInput V lam r) (l : ℕ) (hl : 1 ≤ l)
    (Z : CMatrix d) (hZ : matrixOpNorm Z ≤ 1) :
    hsNorm ((matrixLazyMarkov V ^ l) Z -
      forwardAverage (fun j ↦ (V j)⁻¹) ((matrixLazyMarkov V ^ l) Z)) ^ 2 ≤
        mixingBeta lam r l ^ 2 := by
  have he : matrixMarkovEnergy V ((matrixLazyMarkov V ^ l) Z) ≤ mixingBeta lam r l ^ 2 := by
    exact (Spectral.blueprint_energy_iteration d m V lam r hlam hlam1 hr hin Z hZ).2 l hl |>.1
  have hd := forwardAverage_defect_sq_le_energy (fun j ↦ (V j)⁻¹) ((matrixLazyMarkov V ^ l) Z)
  rw [markov_energy_inverse] at hd
  exact hd.trans he

theorem mixingDual_adjoint_defect_norm_le (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (hr : 0 ≤ r)
    (hin : MatrixSpectralInput V lam r) (l : ℕ) (hl : 1 ≤ l)
    (Z : CMatrix d) (hZ : matrixOpNorm Z ≤ 1) :
    hsNorm ((matrixLazyMarkov V ^ l) Z -
      forwardAverage (fun j ↦ (V j)⁻¹) ((matrixLazyMarkov V ^ l) Z)) ≤
        mixingBeta lam r l := by
  apply (sq_le_sq₀ (hsNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  exact mixingDual_adjoint_defect_sq_le V lam r hlam hlam1 hr hin l hl Z hZ

/-- The pointwise Hilbert-norm displacement bound in `lem:onesidedmixing`. -/
theorem mixingDual_hsNorm (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (hr : 0 ≤ r)
    (hin : MatrixSpectralInput V lam r) (l : ℕ) (hl : 1 ≤ l)
    (Y : CMatrix d) (hY : matrixOpNorm Y ≤ 1) :
    hsNorm ((matrixLazyMarkov V ^ l) (forwardAverage V Y) - (matrixLazyMarkov V ^ l) Y) ≤
      Real.sqrt (mixingBeta lam r l) := by
  let F := matrixLazyMarkov V ^ l
  let A := forwardAverage V
  let Ai := forwardAverage (fun j ↦ (V j)⁻¹)
  let W := F (A Y - Y)
  have hW : matrixOpNorm W ≤ 1 := by
    apply (matrixLazyMarkov_pow_matrixOpNorm_le V l (A Y - Y)).trans
    rw [show A Y - Y = -(Y - A Y) by abel, matrixOpNorm_neg]
    exact (forwardAverage_defect_opNorm_le V Y).trans hY
  have hD : hsNorm (F W - Ai (F W)) ≤ mixingBeta lam r l :=
    mixingDual_adjoint_defect_norm_le V lam r hlam hlam1 hr hin l hl W hW
  have hpair : normalizedTrace (star W * W) = -normalizedTrace (star Y * (F W - Ai (F W))) := by
    calc
      _ = normalizedTrace (star (A Y - Y) * F W) := matrixLazyMarkov_pow_pairing V l _ _
      _ = -normalizedTrace (star Y * (F W - Ai (F W))) := by
        rw [star_sub, sub_mul, normalizedTrace_sub, forwardAverage_pairing]
        simp only [mul_sub, normalizedTrace_sub]
        abel
  have hY2 : hsNorm Y ≤ 1 := (hsNorm_le_matrixOpNorm Y).trans hY
  have hsquare : hsNorm W ^ 2 ≤ mixingBeta lam r l := by
    calc
      _ = (normalizedTrace (star W * W)).re := by
        simp only [normalizedTrace_gram, Complex.ofReal_re]
      _ = -(normalizedTrace (star Y * (F W - Ai (F W)))).re := by
        rw [hpair]
        simp
      _ ≤ |(normalizedTrace (star Y * (F W - Ai (F W)))).re| := neg_le_abs _
      _ ≤ hsNorm Y * hsNorm (F W - Ai (F W)) := abs_normalizedTrace_pairing_re_le _ _
      _ ≤ 1 * mixingBeta lam r l :=
        mul_le_mul hY2 hD (hsNorm_nonneg _) zero_le_one
      _ = mixingBeta lam r l := one_mul _
  have hnorm : hsNorm W ≤ Real.sqrt (mixingBeta lam r l) := by
    apply (sq_le_sq₀ (hsNorm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (show 0 ≤ mixingBeta lam r l from Real.sqrt_nonneg _)]
  simpa only [W, F, A, map_sub] using hnorm

/-- The pointwise squared-Hilbert-norm variation bound in `lem:onesidedmixing`. -/
theorem mixingDual_hsNorm_sq (V : Fin m → UnitaryMatrix d)
    (lam r : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) (hr : 0 ≤ r)
    (hin : MatrixSpectralInput V lam r) (l : ℕ) (hl : 1 ≤ l)
    (Y : CMatrix d) (hY : matrixOpNorm Y ≤ 1) :
    |hsNorm ((matrixLazyMarkov V ^ l) (forwardAverage V Y)) ^ 2 -
      hsNorm ((matrixLazyMarkov V ^ l) Y) ^ 2| ≤ 2 * mixingBeta lam r l := by
  let F := matrixLazyMarkov V ^ l
  let A := forwardAverage V
  let Ai := forwardAverage (fun j ↦ (V j)⁻¹)
  let U := F (A Y)
  let W := F Y
  have hA : matrixOpNorm (A Y) ≤ 1 := (forwardAverage_opNorm_le V Y).trans hY
  have hU : matrixOpNorm U ≤ 1 := (matrixLazyMarkov_pow_matrixOpNorm_le V l (A Y)).trans hA
  have hW : matrixOpNorm W ≤ 1 := (matrixLazyMarkov_pow_matrixOpNorm_le V l Y).trans hY
  have hDU : hsNorm (F U - Ai (F U)) ≤ mixingBeta lam r l :=
    mixingDual_adjoint_defect_norm_le V lam r hlam hlam1 hr hin l hl U hU
  have hDW : hsNorm (F W - Ai (F W)) ≤ mixingBeta lam r l :=
    mixingDual_adjoint_defect_norm_le V lam r hlam hlam1 hr hin l hl W hW
  have hsum : hsNorm (F (U + W) - Ai (F (U + W))) ≤ 2 * mixingBeta lam r l := by
    calc
      _ = hsNorm ((F U - Ai (F U)) + (F W - Ai (F W))) := by
        congr 1
        simp only [map_add]
        abel
      _ ≤ hsNorm (F U - Ai (F U)) + hsNorm (F W - Ai (F W)) := hsNorm_add_le _ _
      _ ≤ 2 * mixingBeta lam r l := by linarith
  have ha : normalizedTrace (star (F (U + W)) * A Y) =
      normalizedTrace (star (Ai (F (U + W))) * Y) := by
    have h := forwardAverage_pairing (fun j ↦ (V j)⁻¹) (F (U + W)) Y
    simpa only [inv_inv, A, Ai] using h.symm
  have hpair : normalizedTrace (star (U + W) * F (A Y - Y)) =
      -normalizedTrace (star (F (U + W) - Ai (F (U + W))) * Y) := by
    calc
      _ = normalizedTrace (star (F (U + W)) * (A Y - Y)) :=
        (matrixLazyMarkov_pow_pairing V l (U + W) (A Y - Y)).symm
      _ = -normalizedTrace (star (F (U + W) - Ai (F (U + W))) * Y) := by
        rw [mul_sub, normalizedTrace_sub, ha, star_sub, sub_mul, normalizedTrace_sub]
        abel
  have hcross : (normalizedTrace (star W * U)).re = (normalizedTrace (star U * W)).re := by
    have h := congrArg Complex.re (normalizedTrace_star (star U * W))
    simpa only [star_mul, star_star, Complex.star_def, Complex.conj_re] using h
  have hid : hsNorm U ^ 2 - hsNorm W ^ 2 =
      (normalizedTrace (star (U + W) * F (A Y - Y))).re := by
    have hUW : F (A Y - Y) = U - W := by simp only [F, A, U, W, map_sub]
    rw [hUW]
    simp only [star_add, add_mul, mul_sub, normalizedTrace_add, normalizedTrace_sub,
      normalizedTrace_gram, Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    rw [hcross]
    ring
  have hY2 : hsNorm Y ≤ 1 := (hsNorm_le_matrixOpNorm Y).trans hY
  rw [show (matrixLazyMarkov V ^ l) (forwardAverage V Y) = U from rfl,
    show (matrixLazyMarkov V ^ l) Y = W from rfl, hid, hpair]
  calc
    _ = |(normalizedTrace (star (F (U + W) - Ai (F (U + W))) * Y)).re| := abs_neg _
    _ ≤ hsNorm (F (U + W) - Ai (F (U + W))) * hsNorm Y :=
      abs_normalizedTrace_pairing_re_le _ _
    _ ≤ (2 * mixingBeta lam r l) * 1 :=
      mul_le_mul hsum hY2 (hsNorm_nonneg _) (by unfold mixingBeta; positivity)
    _ = 2 * mixingBeta lam r l := mul_one _

end PolyCounterexample.Normalization
