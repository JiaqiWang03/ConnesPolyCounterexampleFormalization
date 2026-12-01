module

public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionAverages
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyPerturbation
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Spectral.ApproximateCommutants
public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionSmoothingBudget

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis RigidityParameters
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

theorem sync_projection_budget (q : ℕ) :
    134 * Real.sqrt (dyadic (2*q+16)) ≤ dyadic q := by
  rw [show 2*q+16 = (q+8)*2 by omega, ← dyadic_pow, Real.sqrt_sq (dyadic_pos _).le]
  calc
    _ ≤ 2^8 * dyadic (q+8) := mul_le_mul_of_nonneg_right (by norm_num) (dyadic_pos _).le
    _ = _ := by rw [mul_comm, dyadic_mul_cancel]

/-- Combine the corrected-filter approximation with energy perturbation to
obtain the final smoothing and commutator estimates. -/
theorem sync_conclusion {d : ℕ} [NeZero d] (U : Fin 375 → UnitaryMatrix d)
    (N : ℕ) (hN : 1 ≤ N) (r e p z : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hin : MatrixSpectralInput U (1/96) r)
    (V : Fin (375+375) → UnitaryMatrix d) (A : StarSubalgebra ℂ (CMatrix d))
    (hedit : ∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2 ≤ e^2)
    (hproj : matrixMixedNorm (matrixLazyMarkov V ^ N - matrixTraceProjection A) ≤ p)
    (hpz : p ≤ z) (hez : (N:ℝ)*e ≤ z)
    (hbz : Real.sqrt ((1-(1/96:ℝ))^N + 96*r) ≤ z)
    (hdz : Real.sqrt (192*(N:ℝ)*r) ≤ z) :
    (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - matrixTraceProjection A X) ≤
        Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + 3 * z) ∧
    (∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 → ∀ j,
      hsNorm ((U j).val * a - a * (U j).val) ≤ 6 * Real.sqrt 375 * z) := by
  let M := matrixLazyMarkov U ^ N
  have hnear (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
      hsNorm (M X - matrixTraceProjection A X) ≤ 2 * z := by
    have he' := (corrected_power_error U V e he hedit N X hX).trans hez
    rw [hsNorm_sub_comm] at he'
    have hp := mixed_bound_apply _ (hproj.trans hpz) X hX
    change hsNorm ((matrixLazyMarkov V ^ N) X - matrixTraceProjection A X) ≤ z at hp
    have ht := hsNorm_add_le (M X - (matrixLazyMarkov V ^ N) X)
      ((matrixLazyMarkov V ^ N) X - matrixTraceProjection A X)
    rw [sub_add_sub_cancel] at ht
    exact ht.trans ((add_le_add he' hp).trans_eq (by ring))
  constructor
  · intro X hX
    have hd := original_markov_displacement U N r hr hin X hX
    have ht := hsNorm_add_le (X - M X) (M X - matrixTraceProjection A X)
    rw [sub_add_sub_cancel] at ht
    change hsNorm (X - M X) ≤ _ at hd
    linarith only [hd, hnear X hX, hdz, ht]
  · intro a ha ha1 j
    have hc := hnear a ha1
    rw [matrixTraceProjection_eq_self A a ha, hsNorm_sub_comm] at hc
    have hnew := ((blueprint_energy_iteration d 375 U (1/96) r (by norm_num) (by norm_num)
      hr hin a ha1).2 N hN).1
    have hm := Real.sqrt_le_sqrt hnew
    rw [Real.sqrt_sq (Real.sqrt_nonneg _), show r / (1 / 96) = 96 * r by ring] at hm
    have hbound : Real.sqrt (matrixMarkovEnergy U (M a)) ≤ z := hm.trans hbz
    have hend : Real.sqrt (matrixMarkovEnergy U a) ≤ 3*z :=
      (markov_energy_sqrt_perturb U a (M a)).trans (by linarith only [hc,hbound])
    exact (commutator_le_sqrt_energy U a j).trans
      ((mul_le_mul_of_nonneg_left hend (by positivity : 0 ≤ 2 * Real.sqrt 375)).trans_eq (by ring))

end PolyCounterexample.Spectral
