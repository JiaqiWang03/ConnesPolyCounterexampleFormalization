module

public import PolyCounterexample.Proof.Spectral.BlockCorrection
public import ThomGame.Analysis.MatrixMarkovPerturbation
public import ThomGame.Analysis.MatrixMarkovDuplication
public import ThomGame.Analysis.MatrixMarkovCompletelyPositive
public import ThomGame.Analysis.MatrixNonzeroScalarPartition
public import ThomGame.Analysis.MatrixScalarMixingError
public import ThomGame.Analysis.MatrixMarkovBimodule
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h]

theorem markov_step_of_squared_edit (U V : Fin h → UnitaryMatrix d) (r : ℝ) (hr : 0 ≤ r)
    (hedit : (∑ j, hsNorm ((U j).val - (V j).val)^2) ≤ r^2) (X : CMatrix d) :
    hsNorm (matrixLazyMarkov U X - matrixLazyMarkov V X) ≤ r * matrixOpNorm X := by
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast NeZero.pos h
  have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun j => hsNorm ((U j).val - (V j).val))
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have hm := mul_le_mul_of_nonneg_left hedit (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  have hs : (∑ j, hsNorm ((U j).val - (V j).val)) ≤ (h : ℝ) * r := by
    have hp : (h : ℝ) * r^2 ≤ ((h : ℝ) * r)^2 := by
      have hn := mul_le_mul_of_nonneg_right (show (h : ℝ) ≤ (h : ℝ)^2 by nlinarith) (sq_nonneg r)
      nlinarith
    have hnon := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hsNorm_nonneg ((U j).val - (V j).val))
    have hrh := mul_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ h) hr
    nlinarith
  have hweight : 4 * lazyMarkovWeight h * (∑ j, hsNorm ((U j).val - (V j).val)) ≤ r := by
    have he := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (lazyMarkovWeight_nonneg h))
    have hid : 4 * lazyMarkovWeight h * ((h : ℝ) * r) = r := by
      calc
        _ = 4 * (lazyMarkovWeight h * h) * r := by ring
        _ = _ := by rw [lazyMarkovWeight_mul_card]; ring
    exact he.trans_eq hid
  exact (matrixLazyMarkov_sub_hsNorm_le U V X).trans
    (mul_le_mul_of_nonneg_right hweight (norm_nonneg X))

omit [NeZero h] in
theorem corrected_power_error {m : ℕ} [NeZero m] (U : Fin m → UnitaryMatrix d)
    (V : Fin (m + m) → UnitaryMatrix d) (r : ℝ) (hr : 0 ≤ r)
    (hedit : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ r^2)
    (n : ℕ) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm ((matrixLazyMarkov V ^ n) X - (matrixLazyMarkov U ^ n) X) ≤ (n : ℝ) * r := by
  have he := matrixLazyMarkov_pow_sub_hsNorm_le V (Fin.append U U) r hr
    (markov_step_of_squared_edit V (Fin.append U U) r hr hedit) n X
  rw [matrixLazyMarkov_append_self] at he
  have hm := mul_le_mul_of_nonneg_left hX (mul_nonneg (Nat.cast_nonneg n) hr)
  exact he.trans (by simpa only [mul_one] using hm)

omit [NeZero h] in
/-- Bound both the corrected averaging error and its failure of idempotence. -/
theorem corrected_averaging_errors {m : ℕ} [NeZero m] (U : Fin m → UnitaryMatrix d)
    (V : Fin (m + m) → UnitaryMatrix d) (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε))
    (hedit : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2) ≤ (FilteringParameters.r lam theta)^2) :
    let N := FilteringParameters.N lam theta
    let L := FilteringParameters.L m lam theta
    matrixMixedNorm (matrixLazyMarkov V ^ N - matrixLazyMarkov U ^ L) ≤ 5 * theta / 32 ∧
    matrixMixedNorm ((matrixLazyMarkov V ^ N).comp (matrixLazyMarkov V ^ N) - matrixLazyMarkov V ^ N) ≤
      9 * theta / 32 := by
  let N := FilteringParameters.N lam theta
  let L := FilteringParameters.L m lam theta
  let r := FilteringParameters.r lam theta
  have hr : 0 ≤ r := (FilteringParameters.r_pos hl0 ht0 ht1).le
  have hNr : (N : ℝ) * r = theta / 16 := FilteringParameters.N_mul_r hl0 ht0 ht1
  have hb := FilteringParameters.beta_le_theta (m := m) (lam := lam) (theta := theta)
  constructor
  · apply matrixMixedNorm_le_of_unit_bound _ _ (by positivity)
    intro X hX
    have he := corrected_power_error U V r hr hedit N X hX
    have hf := (spectral_filtering_estimate d m U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin X hX).2.2.2.1
    have htri := hsNorm_add_le
      ((matrixLazyMarkov V ^ N) X - (matrixLazyMarkov U ^ N) X)
      ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov U ^ L) X)
    rw [sub_add_sub_cancel] at htri
    change hsNorm ((matrixLazyMarkov V ^ N) X - (matrixLazyMarkov U ^ L) X) ≤ _
    linarith
  · apply matrixMixedNorm_le_of_unit_bound _ _ (by positivity)
    intro X hX
    have he1 := corrected_power_error U V r hr hedit N X hX
    have he2 := corrected_power_error U V r hr hedit (2 * N) X hX
    have hf := (spectral_filtering_estimate d m U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin X hX).2.2.2.2
    have htri1 := hsNorm_add_le
      ((matrixLazyMarkov V ^ (2 * N)) X - (matrixLazyMarkov U ^ (2 * N)) X)
      ((matrixLazyMarkov U ^ (2 * N)) X - (matrixLazyMarkov U ^ N) X)
    rw [sub_add_sub_cancel] at htri1
    have htri2 := hsNorm_add_le
      ((matrixLazyMarkov V ^ (2 * N)) X - (matrixLazyMarkov U ^ N) X)
      ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov V ^ N) X)
    rw [sub_add_sub_cancel, hsNorm_sub_comm ((matrixLazyMarkov U ^ N) X)] at htri2
    have hpow : (matrixLazyMarkov V ^ N) ((matrixLazyMarkov V ^ N) X) =
        (matrixLazyMarkov V ^ (2 * N)) X := by
      rw [two_mul, pow_add, Module.End.mul_apply]
    change hsNorm ((matrixLazyMarkov V ^ N) ((matrixLazyMarkov V ^ N) X) - (matrixLazyMarkov V ^ N) X) ≤ _
    rw [hpow]
    push_cast at he2
    linarith

end PolyCounterexample.Spectral
