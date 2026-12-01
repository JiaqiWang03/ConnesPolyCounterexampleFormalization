module

public import PolyCounterexample.Spec.ApproximateCommutants
public import PolyCounterexample.Proof.Spectral.SpectralCorrection
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
public import PolyCounterexample.Proof.Matrix.Reconstruction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
open scoped BigOperators CStarAlgebra MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace CommutantParameters

theorem theta_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < theta ζ := by unfold theta; positivity

theorem theta_le {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) : theta ζ ≤ ζ := by
  have hpow : ζ^8 ≤ ζ := by
    calc
      ζ^8 = ζ * ζ^7 := by ring
      _ ≤ ζ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hζ.le hζ1.le) hζ.le
      _ = ζ := mul_one _
  unfold theta
  nlinarith [pow_nonneg hζ.le 8]

theorem theta_lt_one {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) : theta ζ < 1 :=
  (theta_le hζ hζ1).trans_lt hζ1

end CommutantParameters

namespace Spectral

theorem kappa_sqrt_inv {lam : ℝ} (hl : 0 < lam) :
    (Real.sqrt (FilteringParameters.kappa lam))⁻¹ = Real.sqrt (2 / lam) := by
  rw [← Real.sqrt_inv]
  congr 1
  unfold FilteringParameters.kappa
  field_simp

theorem mixed_bound_apply {d : ℕ} [NeZero d]
    (F : CMatrix d →ₗ[ℂ] CMatrix d) {c : ℝ} (hc : matrixMixedNorm F ≤ c)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) : hsNorm (F X) ≤ c :=
  (hsNorm_apply_le_matrixMixedNorm F X).trans
    ((mul_le_mul_of_nonneg_right hc (show 0 ≤ matrixOpNorm X from norm_nonneg X)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hX ((matrixMixedNorm_nonneg F).trans hc)))

/-- Construct the approximately invariant projection algebra and prove its
smoothing and approximate-commutant estimates. -/
theorem approximate_commutants : ApproximateCommutants := by
  intro d m _ _ U lam C ζ ε hl0 hl1 hC hζ0 hζ1 hε0 hε hin
  let theta := CommutantParameters.theta ζ
  have ht0 : 0 < theta := CommutantParameters.theta_pos hζ0
  have ht1 : theta < 1 := CommutantParameters.theta_lt_one hζ0 hζ1
  have htζ : theta ≤ ζ := CommutantParameters.theta_le hζ0 hζ1
  obtain ⟨hsmooth, V, Q, F, hne, _, _, hF, htrace, hpair, hblocks, hidem, hnear, hmix⟩ :=
    spectral_correction_estimate d m U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  obtain ⟨A, _, hrec⟩ := matrix_reconstruction d (Fin Q.n) F hF htrace hpair Q.E
    Q.projection hne Q.orthogonal Q.sum_one hblocks ζ hζ0 hζ1 hidem hmix
  let L := FilteringParameters.L m lam theta
  have hdist (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
      hsNorm (matrixTraceProjection A X - (matrixLazyMarkov U ^ L) X) ≤ ζ + theta := by
    have h1 := mixed_bound_apply _ hrec X hX
    have h2 := mixed_bound_apply _ hnear X hX
    change hsNorm (F X - matrixTraceProjection A X) ≤ ζ at h1
    change hsNorm (F X - (matrixLazyMarkov U ^ L) X) ≤ theta at h2
    rw [hsNorm_sub_comm] at h1
    have htri := hsNorm_add_le (matrixTraceProjection A X - F X)
      (F X - (matrixLazyMarkov U ^ L) X)
    rw [sub_add_sub_cancel] at htri
    linarith
  refine ⟨A, ?_, ?_⟩
  · intro X hX
    have h1 := (hsmooth X hX).1
    rw [kappa_sqrt_inv hl0] at h1
    have h2 := hdist X hX
    rw [hsNorm_sub_comm] at h2
    have htri := hsNorm_add_le (X - (matrixLazyMarkov U ^ L) X)
      ((matrixLazyMarkov U ^ L) X - matrixTraceProjection A X)
    rw [sub_add_sub_cancel] at htri
    linarith
  · intro a ha hna j
    have h1 := (hsmooth a hna).2
    have h2 := hdist a hna
    rw [matrixTraceProjection_eq_self A a ha] at h2
    have he : Real.sqrt (matrixMarkovEnergy U a) ≤ 3 * ζ :=
      (markov_energy_sqrt_perturb U a ((matrixLazyMarkov U ^ L) a)).trans (by linarith)
    exact (commutator_le_sqrt_energy U a j).trans
      (by nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * Real.sqrt (m : ℝ))])

end Spectral

end PolyCounterexample
