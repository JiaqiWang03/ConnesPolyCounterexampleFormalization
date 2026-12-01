module

public import PolyCounterexample.Spec.SectionFour
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Normalization.MixingLedger
public import PolyCounterexample.Proof.Normalization.MedianConcentration
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
import Mathlib.Tactic

/-!
# Quantitative normalization from its two main corollaries

This module assembles central filtering and median comparison using the proved energy iteration
and the numerical ledgers. The original near-inclusion hypotheses are used only in their `V⁻¹`
orientation; the conclusion is returned in the `V` orientation.
-/

@[expose] public noncomputable section
set_option exponentiation.threshold 20000

namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix PolyCounterexample.Normalization
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- Theorem 4.8, assuming only central filtering and median comparison. -/
theorem quantitative_normalization (hcentral : CentralFilter) (hmedian : MedianComparison) :
    QuantitativeNormalization := by
  intro d m _ _ hm A V hP hV
  let k : ℝ := (2 ^ 9)⁻¹
  let r : ℝ := (2 ^ 10000)⁻¹
  let η : ℝ := (2 ^ 800)⁻¹
  let ζ : ℝ := (2 ^ 60)⁻¹
  let ν : ℝ := 32 * ζ
  let n : ℕ := 2 ^ 18 * 20
  have hk0 : 0 < k := by positivity
  have hk1 : k < 1 := by norm_num [k]
  have hr : 0 ≤ r := by positivity
  have hη : 0 ≤ η := by positivity
  have hζ : 0 < ζ := by positivity
  have hζ1 : ζ < 1 := by norm_num [ζ]
  have hn : 1 ≤ n := by norm_num [n]
  have hmix := normalization_mixing_ledger
  dsimp only at hmix
  obtain ⟨hβ, hε, hb, hbudget, hbζ⟩ := hmix
  have hledger := normalization_reverse_ledger m hm
  dsimp only at hledger
  obtain ⟨hcomm_budget, hν_budget, hmedian_budget, hF_budget, hfinal_budget⟩ := hledger
  have hbζ' : 2 * mixingError k r n n + 3 * (n : ℝ) * η ≤ ζ := hbζ
  have hmedian_budget' : Real.sqrt 2 * ν + 16 * ζ ≤ 128 * ζ := hmedian_budget
  obtain ⟨C, hCZ, hC⟩ :=
    (hcentral d m V k r hk0 hk1 hr hP n n hn hn η hη A hV).2 ζ hζ hζ1 hbudget
  have hCA : C ≤ A := hCZ.trans (starSubalgebraCenter_le A)
  have hCnorm (z : CMatrix d) (hz : z ∈ starSubalgebraCenter A) (hnz : matrixOpNorm z ≤ 1) :
      hsNorm ((matrixLazyMarkov V ^ n) z - matrixTraceProjection C z) ≤ 2 * ζ := by
    exact (hC z hz hnz).trans (by linarith [hbζ'])
  have henergy (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :=
    Spectral.blueprint_energy_iteration d m V k r hk0 hk1 hr hP X hX
  have hcomm (j : Fin m) (c : CMatrix d) (hc : c ∈ C) (hnc : matrixOpNorm c ≤ 1) :
      hsNorm ((V j).val * c - c * (V j).val) ≤ 5 * ζ := by
    have hcZ : c ∈ starSubalgebraCenter A := hCZ hc
    have hdist : hsNorm (c - (matrixLazyMarkov V ^ n) c) ≤ 2 * ζ := by
      rw [hsNorm_sub_comm]
      simpa only [matrixTraceProjection_eq_self C c hc] using hCnorm c hcZ hnc
    have hE : Real.sqrt (matrixMarkovEnergy V ((matrixLazyMarkov V ^ n) c)) ≤
        mixingBeta k r n := by
      have h := (henergy c hnc).2 n hn |>.1
      have hs := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (by positivity)] at hs
    have hcommT : hsNorm ((V j).val * ((matrixLazyMarkov V ^ n) c) -
        ((matrixLazyMarkov V ^ n) c) * (V j).val) ≤
        2 * Real.sqrt m * mixingBeta k r n := by
      exact (Spectral.commutator_le_sqrt_energy V ((matrixLazyMarkov V ^ n) c) j).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
    have hpert : hsNorm ((V j).val * (c - (matrixLazyMarkov V ^ n) c) -
        (c - (matrixLazyMarkov V ^ n) c) * (V j).val) ≤ 4 * ζ := by
      exact (contraction_commutator_bound (V j).val
        (c - (matrixLazyMarkov V ^ n) c) (matrixOpNorm_unitary_le (V j))).trans (by linarith)
    have hid : (V j).val * c - c * (V j).val =
        ((V j).val * ((matrixLazyMarkov V ^ n) c) - ((matrixLazyMarkov V ^ n) c) * (V j).val) +
        ((V j).val * (c - (matrixLazyMarkov V ^ n) c) -
          (c - (matrixLazyMarkov V ^ n) c) * (V j).val) := by
      noncomm_ring
    rw [hid]
    calc
      _ ≤ 2 * Real.sqrt m * mixingBeta k r n + 4 * ζ :=
        (hsNorm_add_le _ _).trans (add_le_add hcommT hpert)
      _ = 4 * ζ + 2 * Real.sqrt m * mixingBeta k r n := by ring
      _ ≤ 5 * ζ := hcomm_budget
  have hcorrect (j : Fin m) := exists_unitary_in_commutant_close C (V j)
    (show 0 ≤ 5 * ζ by positivity) (hcomm j)
  choose U hU hdist using hcorrect
  have hUC (j : Fin m) (c : CMatrix d) (hc : c ∈ C) : (U j).val * c = c * (U j).val :=
    ((mem_matrixSubalgebraCommutant_iff C (U j).val).mp (hU j) c hc).symm
  have hVU (j : Fin m) : hsNorm ((V j).val - (U j).val) ≤ 8 * ζ := by
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 5 * ζ by positivity)
    exact (hdist j).trans (by nlinarith)
  have hEA (j : Fin m) : MatrixNearInclusion (matrixUnitaryPullbackAlgebra A (U j)) A ν := by
    have hp := conjugate_near_perturb A (V j)⁻¹ (U j)⁻¹ (δ := 8 * ζ) (hV j) (by
      rw [inverse_unitary_distance, hsNorm_sub_comm]
      exact hVU j)
    have hpν : ConjugateNearInclusion A (U j)⁻¹ ν := by
      intro a ha hna
      exact (hp a ha hna).trans (by convert hν_budget using 1; ring)
    exact pullback_near_of_conjugate_near A (U j) hpν
  obtain ⟨Q⟩ := exists_matrixSubalgebraStarBlocks A
  obtain ⟨M, hM, hMunique, hMC⟩ := hmedian d A C Q hCZ
  let F := matrixBoundedScale (matrixSubalgebraScale A Q) M
  obtain ⟨M₀, hM₀Z, hM₀pos, hM₀spec⟩ :=
    exists_matrixSubalgebraConditionalMedian C A Q hCA
  have hM₀median : M₀ ∈ C ∧ M₀.PosDef ∧
      matrixTraceProjection C (matrixBoundedScale (matrixSubalgebraScale A Q) M₀) =
        (1 / 2 : ℂ) • (1 : CMatrix d) := by
    exact ⟨starSubalgebraCenter_le C hM₀Z, hM₀pos, hM₀spec.2.2.2.2.2⟩
  have hM₀eq : M₀ = M := hMunique M₀ hM₀median
  subst M
  have hM₀ZA : M₀ ∈ starSubalgebraCenter A := hCZ (starSubalgebraCenter_le C hM₀Z)
  have hFZ : F ∈ starSubalgebraCenter A := by
    apply (mem_starSubalgebraCenter_iff A F).mpr
    refine ⟨hM₀spec.2.2.1, ?_⟩
    intro Y hY
    have hYΔ : Commute Y (matrixSubalgebraScale A Q) :=
      (matrixSubalgebraScale_commutes A Q Y hY).symm
    have hYM : Commute Y M₀ := (mem_starSubalgebraCenter_iff A M₀).mp hM₀ZA |>.2 Y hY
    have hinv := matrixCommute_nonsing_inv_right (hYΔ.add_right hYM)
      ((matrixSubalgebraScale_posDef A Q).add hM₀pos).isUnit
    exact (hYΔ.mul_right hinv).eq
  have hnF : matrixOpNorm F ≤ 1 := hM₀spec.2.2.2.1
  have hFexp : matrixTraceProjection C F = (1 / 2 : ℂ) • (1 : CMatrix d) := hM.2.2
  have hmed (j : Fin m) := hMC (U j) (hUC j) ν (by positivity) (hEA j)
  have hcommF (j : Fin m) : hsNorm ((V j).val * F - F * (V j).val) ≤ 128 * ζ := by
    have hmed' : hsNorm (matrixUnitaryConjugation (U j)⁻¹ F - F) ≤ Real.sqrt 2 * ν := by
      simpa only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val, star_star,
        Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose, F] using (hmed j).1
    have hp := matrixUnitaryConjugation_sub_le (V j)⁻¹ (U j)⁻¹ F
    rw [inverse_unitary_distance] at hp
    have hb := mul_le_mul_of_nonneg_left hnF
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hsNorm_nonneg ((V j).val - (U j).val)))
    have ht := hsNorm_add_le
      (matrixUnitaryConjugation (V j)⁻¹ F - matrixUnitaryConjugation (U j)⁻¹ F)
      (matrixUnitaryConjugation (U j)⁻¹ F - F)
    rw [sub_add_sub_cancel, inverse_conjugation_displacement] at ht
    have hb' : 2 * hsNorm ((V j).val - (U j).val) ≤ 16 * ζ := by
      have h := hVU j
      linarith
    calc
      _ ≤ hsNorm (matrixUnitaryConjugation (V j)⁻¹ F - matrixUnitaryConjugation (U j)⁻¹ F) +
          hsNorm (matrixUnitaryConjugation (U j)⁻¹ F - F) := ht
      _ ≤ 2 * hsNorm ((V j).val - (U j).val) * matrixOpNorm F + Real.sqrt 2 * ν :=
        add_le_add hp hmed'
      _ ≤ 2 * hsNorm ((V j).val - (U j).val) * 1 + Real.sqrt 2 * ν :=
        add_le_add hb le_rfl
      _ = 2 * hsNorm ((V j).val - (U j).val) + Real.sqrt 2 * ν := by ring
      _ ≤ 16 * ζ + Real.sqrt 2 * ν := add_le_add hb' le_rfl
      _ = Real.sqrt 2 * ν + 16 * ζ := by ring
      _ ≤ 128 * ζ := hmedian_budget'
  have hEF : matrixMarkovEnergy V F ≤ 2 ^ 12 * ζ ^ 2 := by
    have he : Real.sqrt (matrixMarkovEnergy V F) ≤ 64 * ζ := by
      apply energy_sqrt_of_comm_bound V F (by positivity)
      intro j
      convert hcommF j using 1; ring
    have hnonneg : 0 ≤ matrixMarkovEnergy V F := by
      rw [Spectral.matrixMarkovEnergy_eq_coordinate]
      exact matrixCoordinateEnergy_nonneg V F
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mpr he
    rw [Real.sq_sqrt hnonneg] at hs
    exact hs.trans_eq (by ring)
  have hFdist : hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d)) ≤ 2 ^ 12 * ζ := by
    have hdisplacement : hsNorm (F - (matrixLazyMarkov V ^ n) F) ≤
        Real.sqrt (2 / k * matrixMarkovEnergy V F + 2 * n * r / k) := by
      have h := (henergy F hnF).1 n |>.2.2
      have hs := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq (hsNorm_nonneg _)] at hs
    have hproj : hsNorm ((matrixLazyMarkov V ^ n) F - (1 / 2 : ℂ) • (1 : CMatrix d)) ≤
        2 * ζ := by
      simpa only [hFexp] using hCnorm F hFZ hnF
    have ht := hsNorm_add_le (F - (matrixLazyMarkov V ^ n) F)
      ((matrixLazyMarkov V ^ n) F - (1 / 2 : ℂ) • (1 : CMatrix d))
    rw [sub_add_sub_cancel] at ht
    have hEdiv : 2 / k * matrixMarkovEnergy V F ≤ 2 * (2 ^ 12 * ζ ^ 2) / k := by
      calc
        _ = (2 * matrixMarkovEnergy V F) / k := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hEF (by norm_num)) hk0.le
    calc
      _ ≤ Real.sqrt (2 / k * matrixMarkovEnergy V F + 2 * n * r / k) + 2 * ζ :=
        ht.trans (add_le_add hdisplacement hproj)
      _ ≤ Real.sqrt (2 * (2 ^ 12 * ζ ^ 2) / k + 2 * n * r / k) + 2 * ζ :=
        add_le_add (Real.sqrt_le_sqrt (add_le_add hEdiv le_rfl)) le_rfl
      _ ≤ 2 ^ 12 * ζ := hF_budget
  intro j
  have herror : 2 * Real.sqrt (ν ^ 2 + 8 * hsNorm (F - (1 / 2 : ℂ) • (1 : CMatrix d))) ≤
      2 * Real.sqrt (ν ^ 2 + 8 * (2 ^ 12 * ζ)) := by
    gcongr
  have hrev : MatrixNearInclusion A (matrixUnitaryPullbackAlgebra A (U j))
      (2 * Real.sqrt (ν ^ 2 + 8 * (2 ^ 12 * ζ))) := by
    intro X hX hnX
    obtain ⟨Y, hY, hd⟩ := (hmed j).2 X hX hnX
    exact ⟨Y, hY, hd.trans herror⟩
  have hnear := conjugate_near_of_reverse_pullback A (U j) hrev
  have hfinal := conjugate_near_perturb A (U j) (V j) (δ := 8 * ζ) hnear (hVU j)
  intro a ha hna
  exact (hfinal a ha hna).trans (by
    calc
      2 * Real.sqrt (ν ^ 2 + 8 * (2 ^ 12 * ζ)) + 2 * (8 * ζ) =
          2 * Real.sqrt (ν ^ 2 + 8 * (2 ^ 12 * ζ)) + 16 * ζ := by ring
      _ ≤ ((2 : ℝ) ^ 20)⁻¹ := hfinal_budget)

end PolyCounterexample.Blueprint
