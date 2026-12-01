module

public import PolyCounterexample.Proof.Rigidity.Compression
public import PolyCounterexample.Proof.Rigidity.BlueprintTolerance
public import PolyCounterexample.Proof.Spectral.MarkovEnergyBounds
public import PolyCounterexample.Spec.SectionFour
public import PolyCounterexample.Solution.FiniteSpectral
public import PolyCounterexample.Solution.IntegerSpectral
import Mathlib.Tactic

@[expose] public noncomputable section
set_option exponentiation.threshold 60000
set_option maxRecDepth 10000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis ThomGame.Word FullRelations NormalizationParameters
open scoped Matrix.Norms.L2Operator

/-- Weaken the eigenvalue and residual parameters of a spectral input. -/
private theorem spectral_input_of_larger_lambda {d m : ℕ} [NeZero d] [NeZero m]
    (V : Fin m → UnitaryMatrix d) {lam lam' r r' : ℝ}
    (hlam : lam' ≤ lam) (hr : r ≤ r') (h : MatrixSpectralInput V lam r) :
    MatrixSpectralInput V lam' r' := by
  intro X hX
  have hs := h X hX
  have he : 0 ≤ matrixMarkovEnergy V X := by
    rw [Spectral.matrixMarkovEnergy_eq_coordinate]
    exact matrixCoordinateEnergy_nonneg V X
  have hform :
      (normalizedTrace (star X * (matrixMarkovDefect V (matrixMarkovDefect V X) -
        (lam' : ℂ) • matrixMarkovDefect V X))).re =
      (normalizedTrace (star X * (matrixMarkovDefect V (matrixMarkovDefect V X) -
        (lam : ℂ) • matrixMarkovDefect V X))).re +
        (lam - lam') * matrixMarkovEnergy V X := by
    simp only [mul_sub, Matrix.mul_smul, normalizedTrace_sub, normalizedTrace_smul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      matrixMarkovEnergy]
    ring
  rw [hform]
  have hn : 0 ≤ (lam - lam') * matrixMarkovEnergy V X :=
    mul_nonneg (sub_nonneg.mpr hlam) he
  linarith

/-- The relation tolerance fits the blueprint normalization spectral scale. -/
private theorem normalization_spectral_budget {ε : ℝ}
    (hsmall : ε ≤ RigidityParameters.relationTolerance) :
    26 * ε ≤ ((2 : ℝ) ^ 10000)⁻¹ := by
  have hJ : 10005 ≤ J := by
    calc
      10005 ≤ 2 ^ 14 := by norm_num
      _ ≤ 2 ^ 55226 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ = J := rfl
  have htol : RigidityParameters.relationTolerance ≤ RigidityParameters.dyadic 10005 :=
    RigidityParameters.dyadic_antitone hJ
  have hε' : 26 * ε ≤ 26 * RigidityParameters.dyadic 10005 :=
    mul_le_mul_of_nonneg_left (hsmall.trans htol) (by norm_num)
  refine hε'.trans ?_
  rw [show 10005 = 10000 + 5 by omega, RigidityParameters.dyadic_add]
  have hp := RigidityParameters.dyadic_pos 10000
  have h26 : (26 : ℝ) * RigidityParameters.dyadic 5 ≤ 1 := by
    norm_num [RigidityParameters.dyadic]
  calc
    26 * (RigidityParameters.dyadic 10000 * RigidityParameters.dyadic 5) =
        RigidityParameters.dyadic 10000 * (26 * RigidityParameters.dyadic 5) := by ring
    _ ≤ RigidityParameters.dyadic 10000 * 1 :=
      mul_le_mul_of_nonneg_left h26 hp.le
    _ = ((2 : ℝ) ^ 10000)⁻¹ := by rw [mul_one]; rfl

/-- Compare the finite-relation spectral coefficient with the normalization constant. -/
private theorem sqrt_192_le_inv_sqrt_k :
    Real.sqrt 192 ≤ (Real.sqrt NormalizationParameters.k)⁻¹ := by
  have h := RigidityParameters.spectral_coefficient_le
    (show RigidityParameters.PaperInput 375 (1 / 96) (2 ^ 80) from Or.inl ⟨rfl, rfl, rfl⟩)
  convert h using 1
  norm_num

/-- The 98-relation reflection estimate assembled directly from the blueprint reconstruction
and normalization statements at precision `q = 1700`. -/
theorem reflection_estimate98_of_blueprint
    (hReconstruction : BlueprintCommutantReconstruction)
    (hNormalization : Blueprint.QuantitativeNormalization) :
    ReflectionEstimate98 := by
  intro n _ U ε hε hsmall h
  have hdefects : Defects U ε := (defects98_iff.mp h).1
  let : NeZero FiniteRelations.averagingWords.length :=
    ⟨by rw [FiniteRelations.averagingWords_length]; decide⟩
  have hsH : MatrixSpectralInput (finiteSpectralTuple (FullRelations.finiteTuple U))
      (1 / 96) ((2 ^ 80) * ε) := by
    intro X hX
    simpa only [matrixMarkovDefect, finiteMarkovDefect, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat] using
        Checked.finite_spectral_estimate n (FullRelations.finiteTuple U) ε hε.le hdefects.finite X hX
  obtain ⟨A, hA, hcA⟩ := hReconstruction 1700 n (by norm_num)
    (finiteSpectralTuple (FullRelations.finiteTuple U)) ε hε.le
    (hsmall.le.trans RigidityParameters.relationTolerance_lt_blueprint1700.le) hsH
  have hA' (X : CMatrix n) (hX : matrixOpNorm X ≤ 1) :
      hsNorm (X - matrixTraceProjection A X) ≤
        Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy
          (finiteSpectralTuple (FullRelations.finiteTuple U)) X) + 3 * RigidityParameters.zetaAlg := by
    exact hA X hX
  have hcA' (a : CMatrix n) (ha : a ∈ A) (hna : matrixOpNorm a ≤ 1) (g : Fin 5) :
      commError a (U (basic g)) ≤ NormalizationParameters.epsilon := by
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (FullRelations.basic_mem_averaging g)
    have he := hcA a ha hna j
    have he' : commError a (U (basic g)) ≤
        6 * Real.sqrt 375 * RigidityParameters.zetaAlg := by
      simpa only [commError, finiteSpectralTuple, hj, eval_generator, FullRelations.basic_eq_finite,
        FullRelations.finiteTuple, Function.comp_apply, RigidityParameters.zetaAlg] using he
    exact he'.trans (RigidityParameters.algebra_error_budget.2 375 (1 / 96) (2 ^ 80)
      (Or.inl ⟨rfl, rfl, rfl⟩))
  have hsK : MatrixSpectralInput (FullRelations.actionTuple U) (1 / 144) (26 * ε) := by
    intro X hX
    simpa only [matrixMarkovDefect, integerMarkovDefect, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, neg_mul] using
        Checked.integer_spectral_estimate n (FullRelations.actionTuple U) ε hε.le hdefects.integer X hX
  have hsK' : MatrixSpectralInput (FullRelations.actionTuple U) ((2 : ℝ) ^ 9)⁻¹
      ((2 : ℝ) ^ 10000)⁻¹ := by
    apply spectral_input_of_larger_lambda (FullRelations.actionTuple U)
      (lam := 1 / 144) (r := 26 * ε) (by norm_num)
      (normalization_spectral_budget hsmall.le) hsK
  have hforward (j : Fin 6) :
      ConjugateNearInclusion A (actionTuple U j)⁻¹ ((2 : ℝ) ^ 800)⁻¹ := by
    intro a ha hna
    have hcomm := compressed_basic_commutator U hε.le hsmall.le hdefects a hna (hcA' a ha hna) j
    have henergy := finite_energy_bound U (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28) epsilon_pos.le) hcomm
    have hp := hA' (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)
      (by simpa only [matrixUnitaryConjugation_matrixOpNorm] using hna)
    have hm := mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg 192)
    have hc := mul_le_mul_of_nonneg_right sqrt_192_le_inv_sqrt_k
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 168) epsilon_pos.le)
    have ha := RigidityParameters.algebra_error_budget.1
    have hb := RigidityParameters.compression_budget
    have heta : NormalizationParameters.eta ≤ ((2 : ℝ) ^ 800)⁻¹ := by
      norm_num [NormalizationParameters.eta]
    change hsNorm (matrixUnitaryConjugation (actionTuple U j)⁻¹ a -
      matrixTraceProjection A (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)) ≤ _
    nlinarith
  have hreverse := hNormalization n 6 (by norm_num) A (actionTuple U) hsK' hforward
  let vmat := (U FullRelations.v).val
  have hnv : matrixOpNorm vmat ≤ 1 := matrixOpNorm_unitary_le (U FullRelations.v)
  have hvcomm (g : Fin 5) : commError vmat (U (basic g)) ≤ ε := by
    have he := hdefects.centralization g
    rw [unitaryDist_comm] at he
    exact he
  have henergy := finite_energy_bound U vmat hε.le hvcomm
  have hvclose : hsNorm (vmat - matrixTraceProjection A vmat) ≤ 512 * epsilon / k := by
    have hp := hA' vmat hnv
    have hm := mul_le_mul_of_nonneg_left henergy (Real.sqrt_nonneg 192)
    have heps := hsmall.le.trans RigidityParameters.relationTolerance_le_epsilon
    have he := mul_le_mul_of_nonneg_left heps (by norm_num : (0 : ℝ) ≤ 6)
    have hm' : Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy
        (finiteSpectralTuple (FullRelations.finiteTuple U)) vmat) ≤ Real.sqrt 192 * (6 * epsilon) :=
      hm.trans (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg 192))
    have hc := mul_le_mul_of_nonneg_right sqrt_192_le_inv_sqrt_k
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) epsilon_pos.le)
    have ha := RigidityParameters.algebra_error_budget.1
    have hb := RigidityParameters.centralization_budget
    nlinarith
  let a := matrixTraceProjection A vmat
  have ha : a ∈ A := matrixTraceProjection_mem A vmat
  have hna : matrixOpNorm a ≤ 1 := (matrixTraceProjection_matrixOpNorm_le A vmat).trans hnv
  let u := actionTuple U 0
  let W := matrixUnitaryConjugation u vmat
  let b := matrixTraceProjection A (matrixUnitaryConjugation u a)
  have hb : b ∈ A := matrixTraceProjection_mem A _
  have hnb : matrixOpNorm b ≤ 1 := (matrixTraceProjection_matrixOpNorm_le A _).trans
    (by simpa only [matrixUnitaryConjugation_matrixOpNorm] using hna)
  have hWb : hsNorm (W - b) ≤ 512 * epsilon / k + output := by
    have hfirst : hsNorm (W - matrixUnitaryConjugation u a) ≤ 512 * epsilon / k := by
      change hsNorm (matrixUnitaryConjugation u vmat - matrixUnitaryConjugation u a) ≤ _
      rw [← map_sub, matrixUnitaryConjugation_hsNorm]
      exact hvclose
    have hsecond := hreverse 0 a ha hna
    have ht := hsNorm_add_le (W - matrixUnitaryConjugation u a) (matrixUnitaryConjugation u a - b)
    rw [sub_add_sub_cancel] at ht
    exact ht.trans (add_le_add hfirst hsecond)
  let hmat := (U (z 1)).val
  have hcomm : hsNorm (hmat * b - b * hmat) ≤ epsilon := hcA' b hb hnb 3
  have hpert := Normalization.contraction_commutator_bound hmat (W - b)
    (matrixOpNorm_unitary_le (U (z 1)))
  have hid : hmat * W - W * hmat =
      (hmat * b - b * hmat) + (hmat * (W - b) - (W - b) * hmat) := by
    noncomm_ring
  have ht := hsNorm_add_le (hmat * b - b * hmat) (hmat * (W - b) - (W - b) * hmat)
  rw [← hid] at ht
  have hbudget := RigidityParameters.reflection_budget
  change hsNorm (hmat * W - W * hmat) ≤ _
  linarith

end PolyCounterexample.Rigidity
