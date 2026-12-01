module

public import PolyCounterexample.Proof.Spectral.SpectralFiltering
public import ThomGame.Analysis.MatrixMarkovProjectionImprovement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d m : ℕ} [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)

theorem matrixMarkovEnergy_eq_coordinate (X : CMatrix d) :
    matrixMarkovEnergy U X = matrixCoordinateEnergy U X :=
  matrixLazyMarkov_energy U X

theorem sqrt_energy_div (κ : ℝ) (hκ : 0 ≤ κ) (X : CMatrix d) :
    Real.sqrt (matrixMarkovEnergy U X / κ) =
      (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U X) := by
  rw [matrixMarkovEnergy_eq_coordinate, Real.sqrt_div (matrixCoordinateEnergy_nonneg U X),
    div_eq_inv_mul]

theorem paper_markov_defect_bound (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    matrixMarkovDefectBound U (FilteringParameters.kappa lam) (FilteringParameters.L m lam theta) ≤
      FilteringParameters.beta m lam theta := by
  let κ := FilteringParameters.kappa lam
  let β := FilteringParameters.beta m lam theta
  let L := FilteringParameters.L m lam theta
  let X := matrixMarkovDefectMaximizer U κ L
  have hX : matrixOpNorm X ≤ 1 := matrixMarkovDefectMaximizer_norm_le U κ L
  have hf := spectral_filtering_estimate d m U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin X hX
  change _ ∧ _ ∧ _ ∧ _ ∧ _ at hf
  have hβ : 0 ≤ β := (FilteringParameters.beta_pos hl0 ht0 ht1).le
  have hd := hf.1
  rw [sqrt_energy_div U _ (FilteringParameters.kappa_pos hl0).le] at hd
  have he : matrixCoordinateEnergy U ((matrixLazyMarkov U ^ L) X) ≤ β^2 / 2 := by
    rw [← matrixMarkovEnergy_eq_coordinate]
    exact hf.2.1.trans hf.2.2.1
  change max (max (hsNorm (X - (matrixLazyMarkov U ^ L) X) -
    (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U X)) 0)
      (Real.sqrt (matrixCoordinateEnergy U ((matrixLazyMarkov U ^ L) X))) ≤ β
  apply max_le
  · exact max_le (by linarith) hβ
  · exact Real.sqrt_le_iff.mpr ⟨hβ, he.trans (by nlinarith [sq_nonneg β])⟩

/-- Part (i) of Theorem 3.5, retaining its desired accuracy. -/
theorem spectral_correction_smoothing (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X - (matrixLazyMarkov U ^ FilteringParameters.L m lam theta) X) ≤
      (Real.sqrt (FilteringParameters.kappa lam))⁻¹ * Real.sqrt (matrixMarkovEnergy U X) + theta ∧
    Real.sqrt (matrixMarkovEnergy U ((matrixLazyMarkov U ^ FilteringParameters.L m lam theta) X)) ≤ theta := by
  have hf := spectral_filtering_estimate d m U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin X hX
  have hb0 := (FilteringParameters.beta_pos (m := m) hl0 ht0 ht1).le
  have hb1 := FilteringParameters.beta_le_theta (m := m) (lam := lam) (theta := theta)
  have hd := hf.1
  rw [sqrt_energy_div U _ (FilteringParameters.kappa_pos hl0).le,
    ← matrixMarkovEnergy_eq_coordinate] at hd
  refine ⟨by linarith, ?_⟩
  have he := hf.2.1.trans hf.2.2.1
  have hb2 : (FilteringParameters.beta m lam theta)^2 ≤ (theta / 16)^2 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨ht0.le, by nlinarith⟩

/-- The large good projection and every low-energy subprojection's
correction, as used at the start of Theorem 3.5. The external projection
improvement theorem has a locally compiled proof and its actual input
bound follows here from Lemma 3.4. -/
theorem spectral_projection_improvement (lam C theta ε : ℝ)
    (hl0 : 0 < lam) (hl1 : lam < 1) (hC : 0 ≤ C) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ FilteringParameters.epsilon m lam C theta)
    (hin : MatrixSpectralInput U lam (C * ε)) :
    ∃ R : CMatrix d, IsStarProjection R ∧
      (normalizedTrace (1 - R)).re ≤ FilteringParameters.alpha m lam theta ∧
      (normalizedTrace (1 - R)).re ≤
        FilteringParameters.kappa lam * (FilteringParameters.beta m lam theta)^2 /
          FilteringParameters.alpha m lam theta +
        36 * (FilteringParameters.beta m lam theta)^2 / (FilteringParameters.alpha m lam theta)^2 ∧
      ∀ P, IsStarProjection P → P ≤ R →
        matrixMarkovEnergy U P ≤ FilteringParameters.kappa lam * (normalizedTrace P).re / 64 →
        ∃ F, IsStarProjection F ∧
          hsNorm (F - P)^2 ≤ 36 * (FilteringParameters.kappa lam)⁻¹ * matrixMarkovEnergy U P ∧
          (1 / 3 : ℝ) * (normalizedTrace P).re ≤ (normalizedTrace F).re ∧
          (normalizedTrace F).re ≤ (5 / 3 : ℝ) * (normalizedTrace P).re ∧
          matrixMarkovEnergy U F ≤ FilteringParameters.alpha m lam theta * (normalizedTrace P).re := by
  classical
  let κ := FilteringParameters.kappa lam
  let α := FilteringParameters.alpha m lam theta
  let β := FilteringParameters.beta m lam theta
  let L := FilteringParameters.L m lam theta
  let b := matrixMarkovDefectBound U κ L
  have hκ : 0 < κ := FilteringParameters.kappa_pos hl0
  have hκ1 : κ ≤ 1 := (FilteringParameters.kappa_lt_one hl1).le
  have hα : 0 < α := FilteringParameters.alpha_pos hl0 ht0 ht1
  have hβ : 0 ≤ β := (FilteringParameters.beta_pos hl0 ht0 ht1).le
  have hb0 : 0 ≤ b := matrixMarkovDefectBound_nonneg U κ L
  have hb : b ≤ β := paper_markov_defect_bound U lam C theta ε hl0 hl1 hC ht0 ht1 hε0 hε hin
  have hba : β ≤ α^2 / 64 := FilteringParameters.beta_le_alpha
  obtain ⟨R, hR, htrace, htrace1, hex⟩ := exists_matrixProjection_excluding_two
    (MatrixDistanceBad U κ α L) (MatrixEnergyBad U α L)
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => ⟨h.1, h.2.1⟩)
    (κ * b^2 / α) (36 * b^2 / α^2)
    (fun s hs horth => by
      have ht := matrixDistanceBad_family_trace_bound U κ α hκ hα L (fun i : s => i.val)
        (fun i => hs i.val i.prop) (fun i j hij => horth i.prop j.prop (fun he => hij (Subtype.ext he)))
      rwa [Finset.sum_coe_sort s (fun P : CMatrix d => (normalizedTrace P).re)] at ht)
    (fun s hs horth => by
      have ht := matrixEnergyBad_family_trace_bound U κ α hα L (fun i : s => i.val)
        (fun i => hs i.val i.prop) (fun i j hij => horth i.prop j.prop (fun he => hij (Subtype.ext he)))
      rwa [Finset.sum_coe_sort s (fun P : CMatrix d => (normalizedTrace P).re)] at ht)
  have hbb : b^2 ≤ β^2 := by nlinarith
  have htrace' : (normalizedTrace (1 - R)).re ≤ κ * β^2 / α + 36 * β^2 / α^2 := by
    refine htrace.trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbb hκ.le) hα.le
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) (sq_nonneg α)
  refine ⟨R, hR, badProjection_trace_loss_le κ α β _ hκ1 hα hβ hba htrace1 htrace', htrace', ?_⟩
  intro P hP hPR he
  rw [matrixMarkovEnergy_eq_coordinate] at he
  obtain ⟨F, hF⟩ := exists_matrixProjection_improvement_of_not_bad U κ α hκ hα.le L hP
    (hex P hP hPR).1 (hex P hP hPR).2 he
  refine ⟨F, ?_⟩
  simpa only [MatrixProjectionImprovement, κ, α, matrixMarkovEnergy_eq_coordinate] using hF

end PolyCounterexample.Spectral
