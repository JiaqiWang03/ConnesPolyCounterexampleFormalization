module

public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionPruning
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Spectral.CorrectedAveraging
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra

variable {d : ℕ} [NeZero d]

/-- A contraction nearly fixed by a positive Markov power has small one-step energy. -/
theorem markov_energy_le_power_displacement {m : ℕ} [NeZero m]
    (U : Fin m → UnitaryMatrix d) (N : ℕ) (hN : 1 ≤ N) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    matrixMarkovEnergy U X ≤ hsNorm (X - (matrixLazyMarkov U ^ N) X) := by
  let D := markovResolution U
  let x := finiteMatrixHilbertEquiv d X
  have hs (i) : 0 ≤ D.value i ∧ D.value i ≤ 1 :=
    D.value_range (markovHilbertDefect_nonneg U) (markovHilbertDefect_le_one U) i
  have hdiag : (inner ℂ x (x - ((1 - markovHilbertDefect U) ^ N) x)).re =
      ∑ i, D.weight x i * (1 - (1 - D.value i) ^ N) := by
    apply D.quadratic_diagonal
    intro i
    simp only [map_sub, PiLp.sub_apply, D.filter_coordinate]
    push_cast
    ring
  have hx : ‖x‖ ≤ 1 := by
    change ‖finiteMatrixHilbertEquiv d X‖ ≤ 1
    rw [finiteMatrixHilbert_norm]
    exact (hsNorm_le_matrixOpNorm X).trans hX
  have hy : ‖x - ((1 - markovHilbertDefect U) ^ N) x‖ =
      hsNorm (X - (matrixLazyMarkov U ^ N) X) := by
    rw [← matrixMarkov_filter_hilbert, ← map_sub, finiteMatrixHilbert_norm]
  calc
    matrixMarkovEnergy U X ≤ ∑ i, D.weight x i * (1 - (1 - D.value i) ^ N) := by
      rw [markovResolution_energy]
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg x i)
      have hp : (1 - D.value i) ^ N ≤ 1 - D.value i := by
        calc
          (1 - D.value i) ^ N ≤ (1 - D.value i) ^ 1 :=
            pow_le_pow_of_le_one (by linarith [(hs i).2]) (by linarith [(hs i).1]) hN
          _ = 1 - D.value i := pow_one _
      linarith
    _ = (inner ℂ x (x - ((1 - markovHilbertDefect U) ^ N) x)).re := hdiag.symm
    _ ≤ ‖inner ℂ x (x - ((1 - markovHilbertDefect U) ^ N) x)‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖ * ‖x - ((1 - markovHilbertDefect U) ^ N) x‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖x - ((1 - markovHilbertDefect U) ^ N) x‖ :=
      mul_le_mul hx le_rfl (norm_nonneg _) zero_le_one
    _ = hsNorm (X - (matrixLazyMarkov U ^ N) X) := by rw [one_mul, hy]

/-- The displacement estimate at the symbolic averaging time, specialized to `lam = 1 / 96`. -/
theorem original_markov_displacement (U : Fin 375 → UnitaryMatrix d) (N : ℕ) (r : ℝ)
    (hr : 0 ≤ r) (hin : MatrixSpectralInput U (1 / 96) r) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ N) X) ≤
      Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + Real.sqrt (192 * (N : ℝ) * r) := by
  have hiter := (blueprint_energy_iteration d 375 U (1 / 96) r
    (by norm_num) (by norm_num) hr hin X hX).1 N
  have hd : hsNorm (X - (matrixLazyMarkov U ^ N) X) ^ 2 ≤
      192 * matrixMarkovEnergy U X + 192 * (N : ℝ) * r := by
    calc
      _ ≤ 2 / (1 / 96 : ℝ) * matrixMarkovEnergy U X + 2 * (N : ℝ) * r / (1 / 96 : ℝ) :=
        hiter.2.2
      _ = _ := by ring
  have hE : 0 ≤ matrixMarkovEnergy U X := by
    rw [matrixMarkovEnergy_eq_coordinate]
    exact matrixCoordinateEnergy_nonneg U X
  apply (sq_le_sq₀ (hsNorm_nonneg _)
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mp
  calc
    hsNorm (X - (matrixLazyMarkov U ^ N) X) ^ 2 ≤
        192 * matrixMarkovEnergy U X + 192 * (N : ℝ) * r := hd
    _ ≤ (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) +
        Real.sqrt (192 * (N : ℝ) * r)) ^ 2 := by
      have h₁ : (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X)) ^ 2 =
          192 * matrixMarkovEnergy U X := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hE]
      have h₂ : (Real.sqrt (192 * (N : ℝ) * r)) ^ 2 = 192 * (N : ℝ) * r :=
        Real.sq_sqrt (by positivity)
      rw [add_sq, h₁, h₂]
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 192)
        (Real.sqrt_nonneg (matrixMarkovEnergy U X))) (Real.sqrt_nonneg (192 * (N : ℝ) * r))]

/-- Near idempotence of the corrected power, using only the original energy iteration. -/
theorem corrected_markov_idempotence (U : Fin 375 → UnitaryMatrix d)
    (V : Fin (375 + 375) → UnitaryMatrix d) (N : ℕ) (hN : 1 ≤ N) (r edit : ℝ)
    (hr : 0 ≤ r) (hedit0 : 0 ≤ edit) (hin : MatrixSpectralInput U (1 / 96) r)
    (hedit : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val) ^ 2) ≤ edit ^ 2) :
    matrixMixedNorm ((matrixLazyMarkov V ^ N).comp (matrixLazyMarkov V ^ N) -
      matrixLazyMarkov V ^ N) ≤
        3 * (N : ℝ) * edit + (N : ℝ) * Real.sqrt ((1 - (1 / 96 : ℝ)) ^ N + 96 * r) := by
  apply matrixMixedNorm_le_of_unit_bound _ _ (by positivity)
  intro X hX
  have he1 := corrected_power_error U V edit hedit0 hedit N X hX
  have he2 := corrected_power_error U V edit hedit0 hedit (2 * N) X hX
  have hiter := (blueprint_energy_iteration d 375 U (1 / 96) r
    (by norm_num) (by norm_num) hr hin X hX).2 N hN
  have htail : hsNorm ((matrixLazyMarkov U ^ (2 * N)) X - (matrixLazyMarkov U ^ N) X) ≤
      (N : ℝ) * Real.sqrt ((1 - (1 / 96 : ℝ)) ^ N + 96 * r) := by
    simpa only [show r / (1 / 96 : ℝ) = 96 * r by ring] using hiter.2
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
  change hsNorm ((matrixLazyMarkov V ^ N) ((matrixLazyMarkov V ^ N) X) -
    (matrixLazyMarkov V ^ N) X) ≤ _
  rw [hpow]
  push_cast at he2 ⊢
  linarith

/-- The abstract corrected-averaging gluing lemma. -/
theorem blueprint_corrected_averaging_approximating_algebra
    (U : Fin 375 → UnitaryMatrix d) (V : Fin (375 + 375) → UnitaryMatrix d)
    (N : ℕ) (r edit sigma rho : ℝ) (hN : 1 ≤ N) (hr : 0 ≤ r) (hedit0 : 0 ≤ edit)
    (hrho : 0 < rho) (hrho_small : rho ≤ 1 / 1024)
    (hin : MatrixSpectralInput U (1 / 96) r)
    (Q : MatrixScalarGapPartition V ((2 : ℝ) ^ 44)⁻¹) (hQne : ∀ i, Q.E i ≠ 0)
    (hedit : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val) ^ 2) ≤ edit ^ 2)
    (hsigma : matrixScalarMixingError Q.E (matrixLazyMarkov V ^ N) ≤ sigma)
    (hsigma_rho : sigma ≤ rho ^ 4)
    (hidempotence : (3 * (N : ℝ) * edit +
      (N : ℝ) * Real.sqrt ((1 - (1 / 96 : ℝ)) ^ N + 96 * r)) ^ 2 ≤ rho ^ 7) :
    ∃ A : StarSubalgebra ℂ (CMatrix d), matrixPartitionScalarAlgebra Q.E ≤ A ∧
      matrixMixedNorm (matrixLazyMarkov V ^ N - matrixTraceProjection A) ≤
        134 * Real.sqrt rho := by
  let F := matrixMarkovPowerCP V N
  have hF : F 1 = 1 := matrixLazyMarkov_pow_one V N
  have htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X := matrixLazyMarkov_pow_trace V N
  have hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y) :=
    matrixLazyMarkov_pow_pairing V N
  have hid := corrected_markov_idempotence U V N hN r edit hr hedit0 hin hedit
  have hid_sq : matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ^ 2 ≤
      rho ^ 7 :=
    (pow_le_pow_left₀ (matrixMixedNorm_nonneg _) hid 2).trans hidempotence
  obtain ⟨A, hD, hA⟩ := blueprint_exists_matrixALT_approximating_algebra F hF htrace hpair
    Q.E Q.projection hQne Q.orthogonal Q.sum_one (Q.markov_pow_bimodule N) rho hrho hrho_small
    (hsigma.trans hsigma_rho) hid_sq
  exact ⟨A, hD, hA⟩

set_option maxHeartbeats 1000000 in
/-- Corrected averaging gives the two conclusions of the original reconstruction theorem. -/
theorem blueprint_corrected_averaging_interface (q : ℕ)
    (U : Fin 375 → UnitaryMatrix d) (V : Fin (375 + 375) → UnitaryMatrix d)
    (N : ℕ) (r edit sigma rho : ℝ) (hN : 1 ≤ N) (hr : 0 ≤ r) (hedit0 : 0 ≤ edit)
    (hrho : 0 < rho) (hrho_small : rho ≤ 1 / 1024)
    (hin : MatrixSpectralInput U (1 / 96) r)
    (Q : MatrixScalarGapPartition V ((2 : ℝ) ^ 44)⁻¹) (hQne : ∀ i, Q.E i ≠ 0)
    (hedit : (∑ j, hsNorm ((V j).val - (Fin.append U U j).val) ^ 2) ≤ edit ^ 2)
    (hsigma : matrixScalarMixingError Q.E (matrixLazyMarkov V ^ N) ≤ sigma)
    (hsigma_rho : sigma ≤ rho ^ 4)
    (hidempotence : (3 * (N : ℝ) * edit +
      (N : ℝ) * Real.sqrt ((1 - (1 / 96 : ℝ)) ^ N + 96 * r)) ^ 2 ≤ rho ^ 7)
    (hdistance : Real.sqrt (192 * (N : ℝ) * r) + (N : ℝ) * edit +
      134 * Real.sqrt rho ≤ 3 * ((2 : ℝ) ^ q)⁻¹)
    (hcommutator : 2 * edit + 2 * Real.sqrt 750 * Real.sqrt (134 * Real.sqrt rho) ≤
      6 * Real.sqrt 375 * ((2 : ℝ) ^ q)⁻¹) :
    ∃ A : StarSubalgebra ℂ (CMatrix d),
      (∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
        hsNorm (X - matrixTraceProjection A X) ≤
          Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + 3 * ((2 : ℝ) ^ q)⁻¹) ∧
      (∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 → ∀ j,
        hsNorm ((U j).val * a - a * (U j).val) ≤
          6 * Real.sqrt 375 * ((2 : ℝ) ^ q)⁻¹) := by
  obtain ⟨A, _hD, hA⟩ := blueprint_corrected_averaging_approximating_algebra U V N r edit sigma rho
    hN hr hedit0 hrho hrho_small hin Q hQne hedit hsigma hsigma_rho hidempotence
  have hpoint (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
      hsNorm ((matrixLazyMarkov V ^ N) X - matrixTraceProjection A X) ≤
        134 * Real.sqrt rho := by
    have h := hsNorm_apply_le_matrixMixedNorm (matrixLazyMarkov V ^ N - matrixTraceProjection A) X
    exact (h.trans (by simpa using mul_le_mul_of_nonneg_left hX (matrixMixedNorm_nonneg
      (matrixLazyMarkov V ^ N - matrixTraceProjection A)))).trans hA
  refine ⟨A, ?_, ?_⟩
  · intro X hX
    have hdisp := original_markov_displacement U N r hr hin X hX
    have he := corrected_power_error U V edit hedit0 hedit N X hX
    rw [hsNorm_sub_comm ((matrixLazyMarkov V ^ N) X)] at he
    have hp := hpoint X hX
    calc
      hsNorm (X - matrixTraceProjection A X) = hsNorm ((X - (matrixLazyMarkov V ^ N) X) +
          ((matrixLazyMarkov V ^ N) X - matrixTraceProjection A X)) := by
        congr 1
        abel
      _ ≤ hsNorm (X - (matrixLazyMarkov V ^ N) X) +
          hsNorm ((matrixLazyMarkov V ^ N) X - matrixTraceProjection A X) := hsNorm_add_le _ _
      _ ≤ (hsNorm (X - (matrixLazyMarkov U ^ N) X) +
          hsNorm ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov V ^ N) X)) +
          134 * Real.sqrt rho := by
        have ht := hsNorm_add_le (X - (matrixLazyMarkov U ^ N) X)
          ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov V ^ N) X)
        rw [sub_add_sub_cancel] at ht
        exact add_le_add ht hp
      _ ≤ (Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) +
          Real.sqrt (192 * (N : ℝ) * r)) + (N : ℝ) * edit + 134 * Real.sqrt rho :=
        add_le_add (add_le_add hdisp he) le_rfl
      _ ≤ Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + 3 * ((2 : ℝ) ^ q)⁻¹ := by
        linarith
  · intro a ha ha1 j
    have hfix := hpoint a ha1
    rw [matrixTraceProjection_eq_self A a ha] at hfix
    have henergy := markov_energy_le_power_displacement V N hN a ha1
    rw [hsNorm_sub_comm a] at henergy
    have hsqrt : Real.sqrt (matrixMarkovEnergy V a) ≤ Real.sqrt (134 * Real.sqrt rho) :=
      Real.sqrt_le_sqrt (henergy.trans hfix)
    have hV := commutator_le_sqrt_energy V a (Fin.castAdd 375 j)
    have hV' : hsNorm ((V (Fin.castAdd 375 j)).val * a - a * (V (Fin.castAdd 375 j)).val) ≤
        2 * Real.sqrt 750 * Real.sqrt (134 * Real.sqrt rho) :=
      hV.trans (mul_le_mul_of_nonneg_left hsqrt (by positivity))
    have hsingle : hsNorm ((V (Fin.castAdd 375 j)).val - (U j).val) ^ 2 ≤ edit ^ 2 := by
      calc
        _ = hsNorm ((V (Fin.castAdd 375 j)).val -
            (Fin.append U U (Fin.castAdd 375 j)).val) ^ 2 := by simp
        _ ≤ ∑ k, hsNorm ((V k).val - (Fin.append U U k).val) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg
            (hsNorm ((V k).val - (Fin.append U U k).val))) (Finset.mem_univ _)
        _ ≤ edit ^ 2 := hedit
    have hedit_j : hsNorm ((V (Fin.castAdd 375 j)).val - (U j).val) ≤ edit := by
      have h := Real.sqrt_le_sqrt hsingle
      rwa [Real.sqrt_sq (hsNorm_nonneg _), Real.sqrt_sq hedit0] at h
    have hedit_j' : hsNorm ((U j).val - (V (Fin.castAdd 375 j)).val) ≤ edit := by
      rwa [hsNorm_sub_comm]
    have hid : (U j).val * a - a * (U j).val =
        ((V (Fin.castAdd 375 j)).val * a - a * (V (Fin.castAdd 375 j)).val) +
        ((U j).val - (V (Fin.castAdd 375 j)).val) * a +
        a * ((V (Fin.castAdd 375 j)).val - (U j).val) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [hid]
    calc
      _ ≤ hsNorm ((V (Fin.castAdd 375 j)).val * a - a * (V (Fin.castAdd 375 j)).val) +
          hsNorm (((U j).val - (V (Fin.castAdd 375 j)).val) * a) +
          hsNorm (a * ((V (Fin.castAdd 375 j)).val - (U j).val)) :=
        (hsNorm_add_le _ _).trans (add_le_add_left (hsNorm_add_le _ _) _)
      _ ≤ 2 * Real.sqrt 750 * Real.sqrt (134 * Real.sqrt rho) + edit * matrixOpNorm a +
          matrixOpNorm a * edit := by
        apply add_le_add (add_le_add hV' ((hsNorm_mul_le_right _ _).trans
          (mul_le_mul_of_nonneg_right hedit_j' (matrixOpNorm_nonneg a)))) _
        exact (hsNorm_mul_le_left a ((V (Fin.castAdd 375 j)).val - (U j).val)).trans
          (mul_le_mul_of_nonneg_left hedit_j (matrixOpNorm_nonneg a))
      _ ≤ 2 * edit + 2 * Real.sqrt 750 * Real.sqrt (134 * Real.sqrt rho) := by
        have h1 := mul_le_mul_of_nonneg_left ha1 hedit0
        have h2 := mul_le_mul_of_nonneg_right ha1 hedit0
        nlinarith
      _ ≤ 6 * Real.sqrt 375 * ((2 : ℝ) ^ q)⁻¹ := hcommutator

end PolyCounterexample.Spectral
