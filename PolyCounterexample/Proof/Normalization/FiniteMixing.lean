module

public import PolyCounterexample.Proof.Normalization.AverageExpectation
public import PolyCounterexample.Proof.Spectral.ApproximateCommutants
public import ThomGame.Analysis.MatrixUnitaryDouble
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

theorem poincare_energy_lower {k b E r : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hE : 0 ≤ E) (hr : 0 ≤ r)
    (h : r ≤ (Real.sqrt k)⁻¹ * Real.sqrt E + b) : (k / 2) * r^2 - k * b^2 ≤ E := by
  let a := (Real.sqrt k)⁻¹ * Real.sqrt E
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs : r^2 ≤ (a + b)^2 := (sq_le_sq₀ hr (add_nonneg ha hb)).mpr h
  have hsum : r^2 ≤ 2 * a^2 + 2 * b^2 := by nlinarith [sq_nonneg (a - b)]
  have he : k * a^2 = E := by
    dsimp [a]
    rw [mul_pow, inv_pow, Real.sq_sqrt hk.le, Real.sq_sqrt hE]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hsum hk.le]

variable {d m : ℕ} [NeZero d] [NeZero m]

theorem corrected_average_decay (B : StarSubalgebra ℂ (CMatrix d)) (U : Fin m → UnitaryMatrix d)
    (hU : ∀ j, (U j).val ∈ StarSubalgebra.centralizer ℂ (B : Set (CMatrix d)))
    {k b : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 ≤ b)
    (hP : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤ (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy U X) + b)
    (n : ℕ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm ((forwardAverage U ^ n) X - matrixTraceProjection B X) ≤
      Real.sqrt ((1 - k / 2)^n) + Real.sqrt 2 * b := by
  let q := 1 - k / 2
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hsquare : ∀ n : ℕ, hsNorm ((forwardAverage U ^ n) X - matrixTraceProjection B X)^2 ≤ q^n + 2 * b^2 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      have hp := expectation_pythagorean B X 0 B.zero_mem
      simp only [sub_zero] at hp
      have hn := (hsNorm_le_matrixOpNorm X).trans hX
      nlinarith [sq_nonneg (hsNorm (matrixTraceProjection B X)), hsNorm_nonneg X, sq_nonneg b]
    | succ n ih =>
      let Y := (forwardAverage U ^ n) X
      have hY : matrixOpNorm Y ≤ 1 := (forwardAverage_pow_opNorm_le U n X).trans hX
      have he := poincare_energy_lower hk hb
        (by rw [Spectral.matrixMarkovEnergy_eq_coordinate]; exact matrixCoordinateEnergy_nonneg U Y)
        (hsNorm_nonneg _) (hP Y hY)
      have hd := forwardAverage_dissipation U Y
      have hp := expectation_pythagorean B Y 0 B.zero_mem
      have hp' := expectation_pythagorean B (forwardAverage U Y) 0 B.zero_mem
      simp only [sub_zero, forwardAverage_expectation_left U B hU] at hp hp'
      have hPY : matrixTraceProjection B Y = matrixTraceProjection B X := forwardAverage_pow_expectation U B hU n X
      rw [hPY] at he hp hp'
      rw [show (forwardAverage U ^ (n + 1)) X = forwardAverage U Y by
        dsimp only [Y]; rw [pow_succ', Module.End.mul_apply]]
      change hsNorm (forwardAverage U Y - matrixTraceProjection B X)^2 ≤ q^(n + 1) + 2 * b^2
      have hm := mul_le_mul_of_nonneg_left ih hq
      rw [pow_succ q n]
      change hsNorm (Y - matrixTraceProjection B X)^2 ≤ q^n + 2 * b^2 at ih
      change q * hsNorm (Y - matrixTraceProjection B X)^2 ≤ q * (q^n + 2 * b^2) at hm
      dsimp only [q] at hm ⊢
      nlinarith
  have hs := hsquare n
  apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
  have hroot := Real.sq_sqrt (pow_nonneg hq n)
  have htwo := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcross := mul_nonneg (Real.sqrt_nonneg (q^n)) (mul_nonneg (Real.sqrt_nonneg 2) hb)
  change hsNorm ((forwardAverage U ^ n) X - matrixTraceProjection B X)^2 ≤
    (Real.sqrt (q^n) + Real.sqrt 2 * b)^2
  nlinarith

theorem corrected_poincare (B : StarSubalgebra ℂ (CMatrix d)) (V U : Fin m → UnitaryMatrix d)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 ≤ ε)
    (hVU : ∀ j, hsNorm ((V j).val - (U j).val) ≤ Real.sqrt 2 * ε)
    (hP : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤ (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + ε)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - matrixTraceProjection B X) ≤ (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy U X) +
      (1 + Real.sqrt (2 / k)) * ε := by
  have he := energy_sqrt_tuple_perturb V U (mul_nonneg (Real.sqrt_nonneg 2) hε) hVU X hX
  have hb : Real.sqrt (matrixMarkovEnergy V X) ≤ Real.sqrt (matrixMarkovEnergy U X) + Real.sqrt 2 * ε := by
    linarith [(le_abs_self _).trans he]
  have hcoeff : (Real.sqrt k)⁻¹ * Real.sqrt 2 = Real.sqrt (2 / k) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_eq_inv_mul]
  have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Real.sqrt_nonneg k))
  have hp := hP X hX
  calc
    _ ≤ (Real.sqrt k)⁻¹ * (Real.sqrt (matrixMarkovEnergy U X) + Real.sqrt 2 * ε) + ε := by linarith
    _ = _ := by rw [mul_add, ← mul_assoc, hcoeff]; ring

theorem forward_finite_mixing (B : StarSubalgebra ℂ (CMatrix d)) (V : Fin m → UnitaryMatrix d)
    (k ε : ℝ) (hk : 0 < k) (hk1 : k ≤ 1) (hε : 0 ≤ ε)
    (hP : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection B X) ≤ (Real.sqrt k)⁻¹ * Real.sqrt (matrixMarkovEnergy V X) + ε)
    (hcomm : ∀ b : CMatrix d, b ∈ B → matrixOpNorm b ≤ 1 → ∀ j,
      hsNorm ((V j).val * b - b * (V j).val) ≤ ε) (n : ℕ) :
    matrixMixedNorm (forwardAverage V ^ n - matrixTraceProjection B) ≤ finiteMixingError k ε n := by
  choose U hU hVU using fun j => exists_unitary_in_commutant_close B (V j) hε (fun b hb hn => hcomm b hb hn j)
  have hb : 0 ≤ (1 + Real.sqrt (2 / k)) * ε := by positivity
  have hq : 0 ≤ 1 - k / 2 := by linarith
  apply matrixMixedNorm_le_of_unit_bound _ _ (by unfold finiteMixingError; positivity)
  intro X hX
  have hdec := corrected_average_decay B U hU hk hk1 hb (corrected_poincare B V U hk hε hVU hP) n X hX
  have hpert := forwardAverage_power_perturb V U (mul_nonneg (Real.sqrt_nonneg 2) hε) hVU n X
  have hx := mul_le_mul_of_nonneg_left hX (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (Real.sqrt_nonneg 2) hε))
  have htri := hsNorm_add_le ((forwardAverage V ^ n) X - (forwardAverage U ^ n) X)
    ((forwardAverage U ^ n) X - matrixTraceProjection B X)
  rw [sub_add_sub_cancel] at htri
  change hsNorm ((forwardAverage V ^ n) X - matrixTraceProjection B X) ≤ _
  unfold finiteMixingError
  nlinarith

theorem markov_energy_inverse (V : Fin m → UnitaryMatrix d) (X : CMatrix d) :
    matrixMarkovEnergy (fun j => (V j)⁻¹) X = matrixMarkovEnergy V X := by
  simp only [Spectral.matrixMarkovEnergy_eq_coordinate, matrixCoordinateEnergy,
    Matrix.UnitaryGroup.inv_val, hsNorm_unitary_star_commutator]

/-- Prove the finite mixing estimate in both the forward and inverse orientations. -/
theorem finite_mixing_estimate : FiniteMixingEstimate := by
  intro d m _ _ B V k ε hk hk1 hε hP hcomm n _
  refine ⟨forward_finite_mixing B V k ε hk hk1 hε hP hcomm n, ?_⟩
  apply forward_finite_mixing B (fun j => (V j)⁻¹) k ε hk hk1 hε
  · intro X hX
    rw [markov_energy_inverse]
    exact hP X hX
  · intro b hb hn j
    simpa only [Matrix.UnitaryGroup.inv_val, hsNorm_unitary_star_commutator]
      using hcomm b hb hn j

end PolyCounterexample.Normalization
