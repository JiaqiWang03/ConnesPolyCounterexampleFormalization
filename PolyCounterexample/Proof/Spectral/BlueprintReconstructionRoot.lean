module

public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionParameters
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Spectral.BlueprintExpandingBlocks
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The Markov power used as the root filter at precision `q`. -/
def reconstructionRootFilter {d : ℕ} (q : ℕ) (U : Fin 375 → UnitaryMatrix d) :
    CMatrix d →ₗ[ℂ] CMatrix d :=
  matrixLazyMarkov U ^ reconstructionTime q

lemma reconstruction_residual_le (q : ℕ) {ε : ℝ} (_hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q) :
    2^80 * ε ≤ reconstructionGamma q^512 := by
  have hεγ : ε ≤ reconstructionGamma q^1024 :=
    hsmall.trans (blueprintReconstructionTolerance_le q)
  have hγ0 : 0 ≤ reconstructionGamma q^512 := pow_nonneg (reconstructionGamma_pos q).le _
  have hmul : (2 : ℝ)^80 * reconstructionGamma q^512 ≤ 1 := by
    calc
      (2 : ℝ)^80 * reconstructionGamma q^512 ≤ (2 : ℝ)^80 * ((2 : ℝ)^80)⁻¹ :=
        mul_le_mul_of_nonneg_left (reconstructionGamma_pow512_le q) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  calc
    2^80 * ε ≤ 2^80 * reconstructionGamma q^1024 :=
      mul_le_mul_of_nonneg_left hεγ (by positivity)
    _ = ((2 : ℝ)^80 * reconstructionGamma q^512) * reconstructionGamma q^512 := by ring
    _ ≤ 1 * reconstructionGamma q^512 := mul_le_mul_of_nonneg_right hmul hγ0
    _ = reconstructionGamma q^512 := one_mul _

lemma reconstruction_markov_decay (q : ℕ) :
    (1 - (1 / 96 : ℝ))^(reconstructionTime q) ≤ reconstructionGamma q^512 := by
  calc
    (1 - (1 / 96 : ℝ))^(reconstructionTime q) ≤
        (Real.exp (-(1 / 96 : ℝ)))^(reconstructionTime q) :=
      pow_le_pow_left₀ (by norm_num) (Real.one_sub_le_exp_neg _) _
    _ = Real.exp ((reconstructionTime q : ℝ) * (-(1 / 96 : ℝ))) := by
      rw [Real.exp_nat_mul]
    _ = Real.exp (-(65536 * (reconstructionScale q : ℝ))) := by
      congr 1
      unfold reconstructionTime
      push_cast
      ring
    _ = (Real.exp 1) ^ (-(65536 * (reconstructionScale q : ℝ)) : ℝ) := by
      rw [Real.exp_one_rpow]
    _ ≤ (2 : ℝ) ^ (-(65536 * (reconstructionScale q : ℝ)) : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [Real.exp_one_gt_d9])
      exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    _ ≤ (2 : ℝ) ^ (-(512 * (reconstructionScale q : ℝ)) : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hS : (0 : ℝ) ≤ reconstructionScale q := Nat.cast_nonneg _
      nlinarith
    _ = reconstructionGamma q^512 := by
      rw [reconstructionGamma_pow_eq_rpow]
      congr 1
      ring

lemma reconstruction_time_gamma_le (q : ℕ) :
    192 * (reconstructionTime q : ℝ) * reconstructionGamma q^256 ≤ 1 := by
  let S := reconstructionScale q
  have hS : 1 ≤ S := reconstructionScale_pos q
  have htime : reconstructionTime q ≤ 2^(32 * S) := by
    calc
      reconstructionTime q ≤ 2^7 * 2^16 * 2^S := by
        unfold reconstructionTime
        gcongr
        · norm_num
        · exact S.lt_two_pow_self.le
      _ = 2^(S + 23) := by rw [pow_add]; norm_num; ring
      _ ≤ 2^(32 * S) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnat : 192 * reconstructionTime q ≤ 2^(255 * S) := by
    calc
      192 * reconstructionTime q ≤ 2^8 * 2^(32 * S) := Nat.mul_le_mul (by norm_num) htime
      _ = 2^(8 + 32 * S) := by rw [pow_add]
      _ ≤ 2^(255 * S) := Nat.pow_le_pow_right (by omega) (by omega)
  have htime_real : 192 * (reconstructionTime q : ℝ) ≤
      (2 : ℝ)^(((255 * S : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hnat
  calc
    192 * (reconstructionTime q : ℝ) * reconstructionGamma q^256 ≤
        (2 : ℝ)^(((255 * S : ℕ) : ℝ)) * reconstructionGamma q^256 :=
      mul_le_mul_of_nonneg_right htime_real (pow_nonneg (reconstructionGamma_pos q).le _)
    _ = (2 : ℝ)^(((255 * S : ℕ) : ℝ)) * (2 : ℝ)^(-(256 : ℝ) * S) := by
      rw [reconstructionGamma_pow_eq_rpow]
      simp only [S, Nat.cast_ofNat]
    _ = (2 : ℝ)^((((255 * S : ℕ) : ℝ)) + (-(256 : ℝ) * S)) := by
      rw [Real.rpow_add (by norm_num)]
    _ = (2 : ℝ)^(-(S : ℝ)) := by
      congr 1
      push_cast
      ring
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (Nat.cast_nonneg _))

lemma reconstruction_time_residual_le (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q) :
    192 * (reconstructionTime q : ℝ) * (2^80 * ε) ≤ reconstructionGamma q^256 := by
  have hr := reconstruction_residual_le q hε hsmall
  have htime := reconstruction_time_gamma_le q
  calc
    192 * (reconstructionTime q : ℝ) * (2^80 * ε) ≤
        192 * (reconstructionTime q : ℝ) * reconstructionGamma q^512 :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (192 * (reconstructionTime q : ℝ) * reconstructionGamma q^256) *
        reconstructionGamma q^256 := by
      rw [show reconstructionGamma q^512 = reconstructionGamma q^256 * reconstructionGamma q^256 by
        rw [← pow_add]]
      ring
    _ ≤ 1 * reconstructionGamma q^256 :=
      mul_le_mul_of_nonneg_right htime (pow_nonneg (reconstructionGamma_pos q).le _)
    _ = reconstructionGamma q^256 := one_mul _

lemma reconstructionGamma_97_pow512_le (q : ℕ) :
    97 * reconstructionGamma q^512 ≤ reconstructionGamma q^256 := by
  have hγ0 : 0 < reconstructionGamma q := reconstructionGamma_pos q
  have hγ256 : reconstructionGamma q^256 ≤ 1 / 97 := by
    calc
      reconstructionGamma q^256 ≤ reconstructionGamma q := by
        simpa using reconstructionGamma_pow_antitone q (m := 256) (n := 1) (by omega)
      _ ≤ ((2 : ℝ)^15)⁻¹ := reconstructionGamma_small q
      _ ≤ 1 / 97 := by norm_num
  calc
    97 * reconstructionGamma q^512 =
        (97 * reconstructionGamma q^256) * reconstructionGamma q^256 := by
      rw [show reconstructionGamma q^512 = reconstructionGamma q^256 * reconstructionGamma q^256 by
        rw [← pow_add]]
      ring
    _ ≤ 1 * reconstructionGamma q^256 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0.le _)
    _ = reconstructionGamma q^256 := one_mul _

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The root-filtered energy is bounded by the squared additive error. -/
lemma reconstructionRootFilter_energy (q d : ℕ) [NeZero d]
    (U : Fin 375 → UnitaryMatrix d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q)
    (hin : MatrixSpectralInput U (1 / 96) (2^80 * ε))
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    matrixMarkovEnergy U (reconstructionRootFilter q U X) ≤ reconstructionGamma q^256 := by
  simp only [reconstructionRootFilter]
  have hr : 0 ≤ 2^80 * ε := mul_nonneg (by positivity) hε
  have hr512 := reconstruction_residual_le q hε hsmall
  have hdecay := reconstruction_markov_decay q
  have hγ0 : 0 < reconstructionGamma q := reconstructionGamma_pos q
  have he := ((blueprint_energy_iteration d 375 U (1 / 96) (2^80 * ε)
    (by norm_num) (by norm_num) hr hin X hX).1 (reconstructionTime q)).1
  have hE : 0 ≤ matrixMarkovEnergy U X := by
    rw [matrixMarkovEnergy_eq_coordinate]
    exact matrixCoordinateEnergy_nonneg U X
  have hE0 : matrixMarkovEnergy U X ≤ 1 := by
    rw [matrixMarkovEnergy_eq_coordinate]
    calc
      matrixCoordinateEnergy U X ≤ hsNorm X^2 := matrixCoordinateEnergy_le_hsNorm_sq U X
      _ ≤ 1^2 := pow_le_pow_left₀ (hsNorm_nonneg X)
        ((hsNorm_le_matrixOpNorm X).trans hX) 2
      _ = 1 := one_pow 2
  have hdecay_mul : (1 - (1 / 96 : ℝ))^(reconstructionTime q) * matrixMarkovEnergy U X ≤
      reconstructionGamma q^512 := by
    calc
      _ ≤ reconstructionGamma q^512 * matrixMarkovEnergy U X :=
        mul_le_mul_of_nonneg_right hdecay hE
      _ ≤ reconstructionGamma q^512 * 1 :=
        mul_le_mul_of_nonneg_left hE0 (pow_nonneg hγ0.le _)
      _ = reconstructionGamma q^512 := mul_one _
  have hr96 : (2^80 * ε) / (1 / 96 : ℝ) ≤ 96 * reconstructionGamma q^512 := by
    rw [show (2^80 * ε) / (1 / 96 : ℝ) = 96 * (2^80 * ε) by ring]
    exact mul_le_mul_of_nonneg_left hr512 (by norm_num)
  calc
    matrixMarkovEnergy U ((matrixLazyMarkov U ^ reconstructionTime q) X) ≤
        (1 - (1 / 96 : ℝ))^(reconstructionTime q) * matrixMarkovEnergy U X +
          (2^80 * ε) / (1 / 96 : ℝ) := he
    _ ≤ reconstructionGamma q^512 + 96 * reconstructionGamma q^512 :=
      add_le_add hdecay_mul hr96
    _ = 97 * reconstructionGamma q^512 := by ring
    _ ≤ reconstructionGamma q^256 := reconstructionGamma_97_pow512_le q

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- Bound the root-filter displacement by the initial energy and additive error. -/
lemma reconstructionRootFilter_distance (q d : ℕ) [NeZero d]
    (U : Fin 375 → UnitaryMatrix d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q)
    (hin : MatrixSpectralInput U (1 / 96) (2^80 * ε))
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - reconstructionRootFilter q U X) ≤
      Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + reconstructionB q := by
  simp only [reconstructionRootFilter]
  have hr : 0 ≤ 2^80 * ε := mul_nonneg (by positivity) hε
  have htime := reconstruction_time_residual_le q hε hsmall
  have hd := ((blueprint_energy_iteration d 375 U (1 / 96) (2^80 * ε)
    (by norm_num) (by norm_num) hr hin X hX).1 (reconstructionTime q)).2.2
  have hE : 0 ≤ matrixMarkovEnergy U X := by
    rw [matrixMarkovEnergy_eq_coordinate]
    exact matrixCoordinateEnergy_nonneg U X
  have hd' : hsNorm (X - (matrixLazyMarkov U ^ reconstructionTime q) X)^2 ≤
      192 * matrixMarkovEnergy U X + reconstructionGamma q^256 := by
    have hrewrite : 2 / (1 / 96 : ℝ) * matrixMarkovEnergy U X +
        2 * (reconstructionTime q : ℝ) * (2^80 * ε) / (1 / 96 : ℝ) =
        192 * matrixMarkovEnergy U X + 192 * (reconstructionTime q : ℝ) * (2^80 * ε) := by
      ring
    rw [hrewrite] at hd
    exact hd.trans (add_le_add le_rfl htime)
  apply (sq_le_sq₀ (hsNorm_nonneg _)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (reconstructionB_pos q).le)).mp
  have hsqrt : (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X))^2 =
      192 * matrixMarkovEnergy U X := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE]
  calc
    _ ≤ 192 * matrixMarkovEnergy U X + reconstructionGamma q^256 := hd'
    _ = (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X))^2 + reconstructionB q^2 := by
      rw [hsqrt, reconstructionB_sq]
    _ ≤ (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + reconstructionB q)^2 := by
      nlinarith [mul_nonneg
        (mul_nonneg (Real.sqrt_nonneg 192) (Real.sqrt_nonneg (matrixMarkovEnergy U X)))
        (reconstructionB_pos q).le]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
/-- The root Markov power satisfies every filter hypothesis of `BlueprintExpandingBlocks`. -/
theorem reconstructionRootFilter_spec (q d : ℕ) [NeZero d] (_hq : 1 ≤ q)
    (U : Fin 375 → UnitaryMatrix d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q)
    (hin : MatrixSpectralInput U (1 / 96) (2^80 * ε)) :
    reconstructionRootFilter q U 1 = 1 ∧
    (∀ X : CMatrix d, 0 ≤ X → 0 ≤ reconstructionRootFilter q U X) ∧
    (∀ X, normalizedTrace (reconstructionRootFilter q U X) = normalizedTrace X) ∧
    (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - reconstructionRootFilter q U X) ≤
        Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + reconstructionB q ∧
      Real.sqrt (matrixMarkovEnergy U (reconstructionRootFilter q U X)) ≤ reconstructionB q) := by
  have hone : reconstructionRootFilter q U 1 = 1 := by
    simpa only [reconstructionRootFilter] using matrixLazyMarkov_pow_one U (reconstructionTime q)
  have hpos : ∀ X : CMatrix d, 0 ≤ X → 0 ≤ reconstructionRootFilter q U X := by
    intro X hX
    simpa only [reconstructionRootFilter] using
      matrixLazyMarkov_pow_nonneg U (reconstructionTime q) X hX
  have htrace : ∀ X, normalizedTrace (reconstructionRootFilter q U X) = normalizedTrace X := by
    intro X
    simpa only [reconstructionRootFilter] using
      matrixLazyMarkov_pow_trace U (reconstructionTime q) X
  have hfilter : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - reconstructionRootFilter q U X) ≤
        Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + reconstructionB q ∧
      Real.sqrt (matrixMarkovEnergy U (reconstructionRootFilter q U X)) ≤ reconstructionB q := by
    intro X hX
    refine ⟨reconstructionRootFilter_distance q d U ε hε hsmall hin X hX, ?_⟩
    have hs := Real.sqrt_le_sqrt (reconstructionRootFilter_energy q d U ε hε hsmall hin X hX)
    rwa [← reconstructionB_sq, Real.sqrt_sq (reconstructionB_pos q).le] at hs
  exact ⟨hone, hpos, htrace, hfilter⟩

/-- The expanding-block conclusion at every blueprint reconstruction precision. -/
theorem blueprint_reconstruction_root (q d : ℕ) [NeZero d] (hq : 1 ≤ q)
    (U : Fin 375 → UnitaryMatrix d) (ε : ℝ) (hε : 0 ≤ ε)
    (hsmall : ε ≤ blueprintReconstructionTolerance q)
    (hin : MatrixSpectralInput U (1 / 96) (2^80 * ε)) :
    ∃ V : Fin (375 + 375) → UnitaryMatrix d,
      Nonempty (MatrixScalarGapPartition V ((2 : ℝ)^44)⁻¹) ∧
      (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ 2^83 * reconstructionT q^4 := by
  have hfilter := reconstructionRootFilter_spec q d hq U ε hε hsmall hin
  exact blueprint_expanding_blocks d U (reconstructionT q) (reconstructionT_pos q)
    (reconstructionT_le_two_pow_neg71 q hq) (reconstructionRootFilter q U)
    hfilter.1 hfilter.2.1 hfilter.2.2.1 hfilter.2.2.2

end PolyCounterexample.Spectral
