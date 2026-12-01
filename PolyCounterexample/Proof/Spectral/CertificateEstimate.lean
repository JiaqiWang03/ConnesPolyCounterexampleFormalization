module

public import PolyCounterexample.Proof.Spectral.CertificateLaplacian
public import PolyCounterexample.Proof.Spectral.CertificateRegroup
public import PolyCounterexample.Proof.Certificates.IntegerData.WeightedBudget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open Certificate.IntegerData IntegerRelations ThomGame.Word
open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real inner product indexed by a flattened pair of basis words. -/
def basisPairing (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (k : Fin 14641) : ℝ :=
  (inner ℂ (basisVector U y ((finProdFinEquiv (m := 121) (n := 121)).symm k).1)
    (basisVector U y ((finProdFinEquiv (m := 121) (n := 121)).symm k).2)).re

/-- The real inner product indexed by a certificate root word. -/
def rootPairing (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (c : ℕ) : ℝ :=
  (inner ℂ y (eval U (roots.get c) y)).re

theorem basisPairing_pairIndex (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (i j : Fin 121) :
    basisPairing U y (pairIndex i j) =
      (inner ℂ (basisVector U y i) (basisVector U y j)).re := by
  have he : pairIndex i j = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [pairIndex, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp [basisPairing, he]

/-- Expand the normalized certificate quadratic form as the Laplacian norm
minus its energy and nonnegative Gram contributions. -/
theorem certificate_quadratic_bound (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    (∑ k, normalizedDifferenceCoefficient k * basisPairing U y k) ≤
      ‖integerLaplacian U y‖ ^ 2 - (701 / 2500 : ℝ) * generatorEnergy U y := by
  rw [← sum_pairIndex]
  simp_rw [basisPairing_pairIndex]
  simp_rw [pairIndex, difference_coefficient_eq]
  have hd : (∑ i, ∑ j, ((deltaCoefficient i.val : ℝ) * (deltaCoefficient j.val : ℝ)) *
      (inner ℂ (basisVector U y i) (basisVector U y j)).re) =
      ‖integerLaplacian U y‖ ^ 2 := by
    rw [← real_combination_norm_sq]
    simp only [Complex.ofReal_intCast]
    rw [delta_combination]
  have hq := certificate_gram_nonneg (basisVector U y)
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at ⊢
  simp only [mul_assoc, ← Finset.mul_sum] at hd
  rw [hd, laplacian_quadratic]
  linarith

/-- Complete Hilbert-space assembly of the rational certificate. The only
input still needed here is the explicitly displayed error for each pair of
basis words; the matrix specialization proves that input from the relators. -/
theorem certificate_spectral_estimate (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (η : ℝ) (hη : 0 ≤ η)
    (hpair : ∀ k : Fin 14641,
      |basisPairing U y k - rootPairing U y (productClasses.get k.val)| ≤ η) :
    -(2 : ℝ) ^ 40 * η ≤
      ‖integerLaplacian U y‖ ^ 2 - (1 / 6 : ℝ) * generatorEnergy U y := by
  have hw := weighted_sum_error normalizedDifferenceCoefficient (basisPairing U y)
    (fun k => rootPairing U y (productClasses.get k.val)) η hpair
  rw [normalized_grouping] at hw
  have hr := residual_radius_four U y (fun c : Fin 5455 => roots.get c.val)
    residualCoefficient root_word_length residual_coefficient_sum
  change -8 * (∑ i, |residualCoefficient i|) * generatorEnergy U y ≤
    ∑ c : Fin 5455, residualCoefficient c * rootPairing U y c.val at hr
  have hb := mul_le_mul_of_nonneg_right normalized_difference_budget.le hη
  have hm := mul_le_mul_of_nonneg_right residual_margin (generatorEnergy_nonneg U y)
  have hq := certificate_quadratic_bound U y
  linarith

/-- The actual path lengths, rather than their common maximum, give a
coefficient budget small enough for the paper's constant 26. -/
theorem certificate_weighted_spectral_estimate (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hpair : ∀ k : Fin 14641,
      |basisPairing U y k - rootPairing U y (productClasses.get k.val)| ≤
        2 * (productDepth k.val : ℝ) * ε) :
    -2000 * ε ≤ ‖integerLaplacian U y‖ ^ 2 - (1 / 6 : ℝ) * generatorEnergy U y := by
  have hw := weighted_sum_error_variable normalizedDifferenceCoefficient (basisPairing U y)
    (fun k => rootPairing U y (productClasses.get k.val))
    (fun k => 2 * (productDepth k.val : ℝ) * ε) hpair
  rw [normalized_grouping] at hw
  have hr := residual_radius_four U y (fun c : Fin 5455 => roots.get c.val)
    residualCoefficient root_word_length residual_coefficient_sum
  change -8 * (∑ i, |residualCoefficient i|) * generatorEnergy U y ≤
    ∑ c : Fin 5455, residualCoefficient c * rootPairing U y c.val at hr
  have hb : (∑ k : Fin 14641, |normalizedDifferenceCoefficient k| *
      (2 * (productDepth k.val : ℝ) * ε)) ≤ 2000 * ε := by
    calc
      _ = (∑ k : Fin 14641, |normalizedDifferenceCoefficient k| *
          (productDepth k.val : ℝ)) * (2 * ε) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ 1000 * (2 * ε) := mul_le_mul_of_nonneg_right weighted_coefficient_budget
        (show 0 ≤ 2 * ε from mul_nonneg (by norm_num) hε)
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_right residual_margin (generatorEnergy_nonneg U y)
  have hq := certificate_quadratic_bound U y
  linarith

end PolyCounterexample.Spectral
