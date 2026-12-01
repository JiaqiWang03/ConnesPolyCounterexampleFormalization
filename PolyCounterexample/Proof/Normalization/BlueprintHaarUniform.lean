module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarMoments
public import ThomGame.Analysis.MatrixCenterProjectionBound
public import ThomGame.Analysis.MatrixContractionUnitaryPair
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# The uniform consequence of the Haar overlap defect

This module proves the final estimate in `Blueprint.HaarOverlap`: every contraction in `B`
is within `2 * sqrt (haarDefect B A μB)` of its trace projection onto `A`.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The residual after trace projection depends continuously on the matrix. -/
theorem continuous_expectationResidual {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) :
    Continuous (fun X : CMatrix d ↦ hsNorm (X - matrixTraceProjection A X)) := by
  exact continuous_hsNorm.comp
    (continuous_id.sub (matrixTraceProjection A).continuous_of_finiteDimensional)

/-- The pointwise inequality behind the Haar uniform estimate. -/
theorem expectationResidual_unitary_le {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (b u : unitary B) :
    hsNorm ((matrixSubalgebraUnitary B b).val -
      matrixTraceProjection A (matrixSubalgebraUnitary B b).val) ≤
    hsNorm ((matrixSubalgebraUnitary B (b * u)).val -
      matrixTraceProjection A (matrixSubalgebraUnitary B (b * u)).val) +
    hsNorm ((matrixSubalgebraUnitary B (star u)).val -
      matrixTraceProjection A (matrixSubalgebraUnitary B (star u)).val) := by
  let b' := (matrixSubalgebraUnitary B b).val
  let u' := (matrixSubalgebraUnitary B u).val
  let x := b' * u'
  let y := star u'
  let Ex := matrixTraceProjection A x
  let Ey := matrixTraceProjection A y
  have hu : u' * y = 1 := (matrixSubalgebraUnitary B u).prop.2
  have hbu : b' = x * y := by
    dsimp only [x, y]
    rw [mul_assoc, hu, mul_one]
  have hdecomp : b' - Ex * Ey = (x - Ex) * y + Ex * (y - Ey) := by
    rw [hbu]
    noncomm_ring
  have hfirst : hsNorm ((x - Ex) * y) = hsNorm (x - Ex) := by
    exact hsNorm_mul_unitary (x - Ex) (matrixSubalgebraUnitary B (star u))
  have hEx : matrixOpNorm Ex ≤ 1 := by
    apply (matrixTraceProjection_matrixOpNorm_le A x).trans
    exact matrixOpNorm_unitary_le (matrixSubalgebraUnitary B (b * u))
  have hsecond : hsNorm (Ex * (y - Ey)) ≤ hsNorm (y - Ey) := by
    calc
      _ ≤ matrixOpNorm Ex * hsNorm (y - Ey) := hsNorm_mul_le_left _ _
      _ ≤ 1 * hsNorm (y - Ey) :=
        mul_le_mul_of_nonneg_right hEx (hsNorm_nonneg _)
      _ = _ := one_mul _
  calc
    _ ≤ hsNorm (b' - Ex * Ey) := matrixTraceProjection_bestApproximation A b' _
      (A.mul_mem (matrixTraceProjection_mem A x) (matrixTraceProjection_mem A y))
    _ = hsNorm ((x - Ex) * y + Ex * (y - Ey)) := by rw [hdecomp]
    _ ≤ hsNorm ((x - Ex) * y) + hsNorm (Ex * (y - Ey)) := hsNorm_add_le _ _
    _ ≤ hsNorm (x - Ex) + hsNorm (y - Ey) := add_le_add hfirst.le hsecond

/-- Taking adjoints does not change the trace-projection residual. -/
theorem expectationResidual_star {d : ℕ} [NeZero d]
    (A : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d) :
    hsNorm (star X - matrixTraceProjection A (star X)) =
      hsNorm (X - matrixTraceProjection A X) := by
  rw [matrixTraceProjection_star, ← star_sub]
  exact hsNorm_conjTranspose (X - matrixTraceProjection A X)

/-- The uniform Haar estimate for a unitary element of `B`. -/
theorem hsNorm_sub_matrixTraceProjection_le_two_sqrt_haarDefect_unitary
    {d : ℕ} [NeZero d] (A B : StarSubalgebra ℂ (CMatrix d)) :
    letI : MeasurableSpace (unitary B) := borel _
    ∀ μ : Measure (unitary B), IsProbabilityMeasure μ → μ.IsMulLeftInvariant →
      ∀ b : unitary B,
        hsNorm ((matrixSubalgebraUnitary B b).val -
          matrixTraceProjection A (matrixSubalgebraUnitary B b).val) ≤
        2 * Real.sqrt (haarDefect B A μ) := by
  borelize ↥(unitary B)
  intro μ hμ hleft b
  let := hμ
  let := hleft
  let : CompactSpace (unitary B) := isCompact_iff_compactSpace.mp
    (isCompact_unitary_of_finiteDimensional (R := B))
  let D : CMatrix d → ℝ := fun X ↦ hsNorm (X - matrixTraceProjection A X)
  let U : unitary B → CMatrix d := fun u ↦ (matrixSubalgebraUnitary B u).val
  have hD : Continuous D := continuous_expectationResidual A
  have hU : Continuous U := by
    change Continuous (fun u : unitary B ↦ u.val.val)
    exact continuous_subtype_val.comp continuous_subtype_val
  have hint (f : unitary B → CMatrix d) (hf : Continuous f) : Integrable (fun u ↦ D (f u)) μ :=
    (hD.comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmul : Integrable (fun u ↦ D (U (b * u))) μ :=
    hint (fun u ↦ U (b * u)) (hU.comp (continuous_const.mul continuous_id))
  have hstar : Integrable (fun u ↦ D (U (star u))) μ :=
    hint (fun u ↦ U (star u)) (hU.comp continuous_star)
  have hstar_integral : (∫ u, D (U (star u)) ∂μ) = ∫ u, D (U u) ∂μ := by
    apply integral_congr_ae
    filter_upwards with u
    exact expectationResidual_star A (U u)
  have hmem : MemLp (fun u ↦ D (U u)) 2 μ :=
    (memLp_two_iff_integrable_sq (hD.comp hU).aestronglyMeasurable).mpr
      (((hD.comp hU).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    Real.HolderConjugate.two_two (f := fun u ↦ D (U u)) (g := fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun u ↦ hsNorm_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one) (by simpa using hmem) (memLp_const 1)
  have hroot : (∫ u, D (U u) ∂μ) ≤ Real.sqrt (haarDefect B A μ) := by
    simpa [haarDefect, D, U, Real.sqrt_eq_rpow] using hcs
  calc
    D (U b) = ∫ _u, D (U b) ∂μ := by simp
    _ ≤ ∫ u, (D (U (b * u)) + D (U (star u))) ∂μ :=
      integral_mono (integrable_const _) (hmul.add hstar) (fun u ↦
        expectationResidual_unitary_le A B b u)
    _ = (∫ u, D (U (b * u)) ∂μ) + ∫ u, D (U (star u)) ∂μ := integral_add hmul hstar
    _ = (∫ u, D (U u) ∂μ) + ∫ u, D (U u) ∂μ := by
      rw [integral_mul_left_eq_self (fun u ↦ D (U u)) b, hstar_integral]
    _ = 2 * ∫ u, D (U u) ∂μ := by ring
    _ ≤ 2 * Real.sqrt (haarDefect B A μ) :=
      mul_le_mul_of_nonneg_left hroot (by norm_num)

/-- A contraction in a finite-dimensional matrix star algebra is the average of two of its
unitaries. -/
theorem exists_subalgebra_unitary_pair_average {d : ℕ} [NeZero d]
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B)
    {b : CMatrix d} (hb : b ∈ B) (hnb : matrixOpNorm b ≤ 1) :
    ∃ v w : unitary B,
      (matrixSubalgebraUnitary B v).val + (matrixSubalgebraUnitary B w).val = (2 : ℂ) • b := by
  let : IsClosed (B : Set (CMatrix d)) := B.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let : StarOrderedRing B := Subtype.starOrderedRing B
  let x : B := ⟨b, hb⟩
  have hgram : bᴴ * b ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg b)).mp
    rw [CStarRing.norm_star_mul_self]
    change matrixOpNorm b * matrixOpNorm b ≤ 1
    nlinarith [matrixOpNorm_nonneg b]
  have hxgram : star x * x ≤ 1 := hgram
  have hblock (j : Fin Q.count) :
      (Q.equiv x j)ᴴ * Q.equiv x j ≤ 1 := by
    have hp : 0 ≤ 1 - star x * x := sub_nonneg.mpr hxgram
    let ρ := (Pi.evalStarAlgHom ℂ (fun j : Fin Q.count ↦ CMatrix (Q.size j)) j).comp
      Q.equiv.toStarAlgHom
    have hm := map_nonneg ρ hp
    rw [← sub_nonneg]
    simp only [map_sub, map_one, map_mul, map_star, Matrix.star_eq_conjTranspose] at hm
    change 0 ≤ 1 - (Q.equiv x j)ᴴ * Q.equiv x j at hm
    exact hm
  choose v w hvw _hv _hw using fun j ↦
    exists_matrixContraction_unitary_pair d (X := Q.equiv x j) (hblock j)
  have hv : (fun j ↦ (v j).val) ∈ unitary ((j : Fin Q.count) → CMatrix (Q.size j)) := by
    constructor
    · ext j a c
      simp
    · ext j a c
      simp
  have hw : (fun j ↦ (w j).val) ∈ unitary ((j : Fin Q.count) → CMatrix (Q.size j)) := by
    constructor
    · ext j a c
      simp
    · ext j a c
      simp
  let v' : unitary B := ⟨Q.equiv.symm (fun j ↦ (v j).val),
    Unitary.map_mem Q.equiv.symm.toStarAlgHom hv⟩
  let w' : unitary B := ⟨Q.equiv.symm (fun j ↦ (w j).val),
    Unitary.map_mem Q.equiv.symm.toStarAlgHom hw⟩
  refine ⟨v', w', ?_⟩
  have he : v'.val + w'.val = (2 : ℂ) • x := by
    have hm : (fun j ↦ (v j).val) + (fun j ↦ (w j).val) = (2 : ℂ) • Q.equiv x := funext hvw
    have he := congrArg Q.equiv.symm hm
    simpa only [Pi.add_apply, map_add, map_smul, StarAlgEquiv.symm_apply_apply, v', w'] using he
  exact congrArg Subtype.val he

/-- The final estimate in `lem:haaroverlap`, for every contraction in `B`. -/
theorem haarOverlap_uniform {d : ℕ} [NeZero d]
    (A B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B) :
    letI : MeasurableSpace (unitary B) := borel _
    ∀ (μB : Measure (unitary B)),
      IsProbabilityMeasure μB → μB.IsMulLeftInvariant →
      ∀ b ∈ B, matrixOpNorm b ≤ 1 →
        hsNorm (b - matrixTraceProjection A b) ≤ 2 * Real.sqrt (haarDefect B A μB) := by
  borelize ↥(unitary B)
  intro μB hμB hleft b hb hnb
  obtain ⟨v, w, hvw⟩ := exists_subalgebra_unitary_pair_average B Q hb hnb
  have hv := hsNorm_sub_matrixTraceProjection_le_two_sqrt_haarDefect_unitary
    A B μB hμB hleft v
  have hw := hsNorm_sub_matrixTraceProjection_le_two_sqrt_haarDefect_unitary
    A B μB hμB hleft w
  have hbavg : b = (2 : ℂ)⁻¹ •
      ((matrixSubalgebraUnitary B v).val + (matrixSubalgebraUnitary B w).val) := by
    rw [hvw, smul_smul]
    norm_num
  have hres : b - matrixTraceProjection A b = (2 : ℂ)⁻¹ •
      (((matrixSubalgebraUnitary B v).val - matrixTraceProjection A (matrixSubalgebraUnitary B v).val) +
       ((matrixSubalgebraUnitary B w).val - matrixTraceProjection A (matrixSubalgebraUnitary B w).val)) := by
    rw [hbavg, map_smul, map_add]
    module
  rw [hres, hsNorm_smul]
  have ht := hsNorm_add_le
    ((matrixSubalgebraUnitary B v).val - matrixTraceProjection A (matrixSubalgebraUnitary B v).val)
    ((matrixSubalgebraUnitary B w).val - matrixTraceProjection A (matrixSubalgebraUnitary B w).val)
  calc
    _ ≤ ‖(2 : ℂ)⁻¹‖ *
        (hsNorm ((matrixSubalgebraUnitary B v).val -
          matrixTraceProjection A (matrixSubalgebraUnitary B v).val) +
         hsNorm ((matrixSubalgebraUnitary B w).val -
          matrixTraceProjection A (matrixSubalgebraUnitary B w).val)) :=
      mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ ≤ ‖(2 : ℂ)⁻¹‖ *
        (2 * Real.sqrt (haarDefect B A μB) + 2 * Real.sqrt (haarDefect B A μB)) :=
      mul_le_mul_of_nonneg_left (add_le_add hv hw) (norm_nonneg _)
    _ = _ := by norm_num; ring

end PolyCounterexample.Blueprint
