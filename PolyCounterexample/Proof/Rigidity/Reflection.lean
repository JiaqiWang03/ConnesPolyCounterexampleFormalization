module

public import PolyCounterexample.Proof.Rigidity.Algebras
public import PolyCounterexample.Proof.Rigidity.Compression
public import PolyCounterexample.Solution.Normalization
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Analysis FullRelations NormalizationParameters
open scoped Matrix.Norms.L2Operator

/-- Derive the reflection commutator estimate from ordinary full-system defects. -/
private theorem reflection_of_defects {n : ℕ} [NeZero n]
    (U : Generator → UnitaryMatrix n) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ε < RigidityParameters.relationTolerance) (h : Defects U ε) :
    let hmat := (U (FullRelations.z 1)).val
    let u := (U (actionGenerator 0)).val
    let W := u * (U FullRelations.v).val * star u
    hsNorm (hmat * W - W * hmat) ≤ 5 * output := by
  have heps := hsmall.le.trans RigidityParameters.relationTolerance_le_epsilon
  obtain ⟨A, B, hA, hcA, hB, hcB⟩ := exists_rigidity_algebras U hε.le hsmall.le h
  have hforward (j : Fin 6) : ConjugateNearInclusion A (actionTuple U j)⁻¹ eta := by
    intro a ha hna
    have hcomm := compressed_basic_commutator U hε.le hsmall.le h a hna (hcA a ha hna) j
    have henergy := finite_energy_bound U (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) epsilon_pos.le) hcomm
    have hp := hA (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)
      (by simpa only [matrixUnitaryConjugation_matrixOpNorm] using hna)
    have hm := mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr (Real.sqrt_nonneg k))
    have hb := RigidityParameters.compression_budget
    change hsNorm (matrixUnitaryConjugation (actionTuple U j)⁻¹ a -
      matrixTraceProjection A (matrixUnitaryConjugation (actionTuple U j)⁻¹ a)) ≤ _
    nlinarith
  have hreverse := Checked.quantitative_normalization n 6 A B (actionTuple U) hB hcB hforward
  let vmat := (U FullRelations.v).val
  have hnv : matrixOpNorm vmat ≤ 1 := matrixOpNorm_unitary_le (U FullRelations.v)
  have hvcomm (g : Fin 5) : commError vmat (U (basic g)) ≤ ε := by
    have he := h.centralization g
    rw [unitaryDist_comm] at he
    exact he
  have henergy := finite_energy_bound U vmat hε.le hvcomm
  have hvclose : hsNorm (vmat - matrixTraceProjection A vmat) ≤ 512 * epsilon / k := by
    have hp := hA vmat hnv
    have hm := mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr (Real.sqrt_nonneg k))
    have he := mul_le_mul_of_nonneg_left heps
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg k)) (by norm_num : (0:ℝ) ≤ 6))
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
  have hcomm : hsNorm (hmat * b - b * hmat) ≤ epsilon := hcA b hb hnb 3
  have hpert := Normalization.contraction_commutator_bound hmat (W-b) (matrixOpNorm_unitary_le (U (z 1)))
  have hid : hmat * W - W * hmat = (hmat*b-b*hmat) + (hmat*(W-b)-(W-b)*hmat) := by noncomm_ring
  have ht := hsNorm_add_le (hmat*b-b*hmat) (hmat*(W-b)-(W-b)*hmat)
  rw [← hid] at ht
  have hbudget := RigidityParameters.reflection_budget
  change hsNorm (hmat * W - W * hmat) ≤ _
  linarith

/-- The full-system reflection estimate uses the original relations throughout. -/
theorem reflection_estimate : ReflectionEstimate := by
  intro n _ U ε hε hsmall _ hstrict
  exact reflection_of_defects U hε hsmall hstrict.le

/-- The augmented full system yields the same reflection estimate. -/
theorem reflection_estimate98 : ReflectionEstimate98 := by
  intro n _ U ε hε hsmall h
  exact reflection_of_defects U hε hsmall (defects98_iff.mp h).1

end PolyCounterexample.Rigidity
