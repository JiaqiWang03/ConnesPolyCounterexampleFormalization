module

public import PolyCounterexample.Proof.Normalization.BlueprintMedianAtoms
public import PolyCounterexample.Proof.Normalization.BlueprintMedianTraceMean
public import PolyCounterexample.Proof.Normalization.BlueprintMedianCenteredMoment
public import PolyCounterexample.Proof.Normalization.BlueprintMedianForward
public import PolyCounterexample.Proof.Normalization.BlueprintMedianReverse
public import PolyCounterexample.Proof.Normalization.BlueprintMedianFromHaar
public import PolyCounterexample.Solution.BlueprintCentralFilter
import Mathlib.Tactic

/-!
# Assembling median comparison and quantitative normalization

The unique conditional median is represented by real coordinates on the blocks of `A`.
Positive-overlap cells choose a common central median parameter.  The forward and reverse
modules then give Corollary 4.7, and the proved central-filter assembly gives Theorem 4.8.
-/

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem real_eq_of_smul_eq_smul {d : ℕ} {X : CMatrix d} (hX : X ≠ 0) {x y : ℝ}
    (h : (x : ℂ) • X = (y : ℂ) • X) : x = y := by
  have hz : ((x - y : ℝ) : ℂ) • X = 0 := by
    rw [Complex.ofReal_sub, sub_smul, h, sub_self]
  have hxy : ((x - y : ℝ) : ℂ) = 0 := (smul_eq_zero.mp hz).resolve_right hX
  exact sub_eq_zero.mp (Complex.ofReal_inj.mp hxy)

private theorem matrixInclusionCell_mul_blockScalar {d : ℕ}
    (C A : StarSubalgebra ℂ (CMatrix d)) (R : MatrixSubalgebraStarBlocks C)
    (P : MatrixSubalgebraStarBlocks A) (hCA : C ≤ A) (a : Fin P.count → ℝ) (i : Fin P.count)
    (k : Fin R.count) :
    matrixInclusionCell C A R P i k * matrixStarBlockScalar A P a =
      (a i : ℂ) • matrixInclusionCell C A R P i k := by
  calc
    _ = matrixStarBlockSupport A P i *
        (matrixStarBlockScalar A P a * matrixStarBlockSupport C R k) := by
      rw [(matrixStarBlockScalar_commutes A P a _
        (hCA (matrixStarBlockSupport_mem C R k))).eq]
      simp only [matrixInclusionCell, Matrix.mul_assoc]
    _ = (matrixStarBlockSupport A P i * matrixStarBlockScalar A P a) *
        matrixStarBlockSupport C R k := by rw [Matrix.mul_assoc]
    _ = _ := by rw [matrixStarBlockScalar_block, Matrix.smul_mul]; rfl

/-- Corollary 4.7, with the median fixed before the unitary and near-inclusion parameters. -/
theorem median_comparison : MedianComparison := by
  classical
  intro d _ A C Q hCZ
  obtain ⟨M, hM, hMunique⟩ := exists_unique_blueprint_median A C Q hCZ
  refine ⟨M, hM, hMunique, ?_⟩
  dsimp only
  let F := matrixBoundedScale (matrixSubalgebraScale A Q) M
  have hCA : C ≤ A := hCZ.trans (starSubalgebraCenter_le A)
  have hMZ : M ∈ starSubalgebraCenter A := hCZ hM.1
  have hMcomm (Y : CMatrix d) (hY : Y ∈ C) : Commute M Y :=
    ((mem_starSubalgebraCenter_iff A M).mp hMZ).2 Y (hCA hY) |>.symm
  obtain ⟨R⟩ := exists_matrixSubalgebraStarBlocks C
  obtain ⟨s, hs, hMs⟩ := exists_blockScalar_of_posDef_of_commutes C R M hM.1 hMcomm hM.2.1
  have hΔM : Commute (matrixSubalgebraScale A Q) M :=
    matrixSubalgebraScale_commutes A Q M (hCA hM.1)
  have hFpos : F.PosDef :=
    matrixBoundedScale_posDef (matrixSubalgebraScale_posDef A Q) hM.2.1 hΔM
  have hFA : F ∈ A := by
    change matrixBoundedScale (matrixSubalgebraScale A Q) M ∈ A
    rw [hMs]
    exact matrixBoundedScale_inclusion_mem C A R Q hCA _ s
      (matrixSubalgebraScale_coefficient_pos A Q) hs
  have hFcomm (Y : CMatrix d) (hY : Y ∈ A) : Commute F Y := by
    have hYΔ : Commute Y (matrixSubalgebraScale A Q) :=
      (matrixSubalgebraScale_commutes A Q Y hY).symm
    have hYM : Commute Y M := (mem_starSubalgebraCenter_iff A M).mp hMZ |>.2 Y hY
    have hinv := matrixCommute_nonsing_inv_right (hYΔ.add_right hYM)
      ((matrixSubalgebraScale_posDef A Q).add hM.2.1).isUnit
    exact (hYΔ.mul_right hinv).symm
  obtain ⟨a, ha, hFa⟩ := exists_blockScalar_of_posDef_of_commutes A Q F hFA hFcomm hFpos
  intro U hUC ν hν hnear
  have hUM : U.val * M = M * U.val := hUC M hM.1
  let E := matrixUnitaryPullbackAlgebra A U
  let QE := matrixUnitaryPullbackBlocks A U Q
  have hCE : C ≤ E := matrixUnitaryPullback_contains_common A U C hCA hUC
  have hG : U.valᴴ * F * U.val = matrixStarBlockScalar E QE a := by
    rw [hFa, matrixStarBlockScalar_unitaryPullback]
  have hscale (j : Fin Q.count) : summandScale E QE j = summandScale A Q j := by
    unfold summandScale
    exact congrArg (fun n : ℕ ↦ (Q.size j : ℝ) / n)
      (matrixUnitaryPullbackBlocks_multiplicity A U Q j)
  have hcoord (i j : Fin Q.count) : ∃ t : ℝ, 0 < t ∧
      (0 < medianOverlapWeight A E Q QE i j →
        a i = summandScale A Q i / (summandScale A Q i + t) ∧
        a j = summandScale A Q j / (summandScale A Q j + t)) := by
    by_cases hij : 0 < medianOverlapWeight A E Q QE i j
    · obtain ⟨k, hik, hjk, hFi, hFj⟩ :=
        unitaryPullback_boundedTransform_coordinates_of_medianOverlapWeight_pos
          A C Q R hCA U hUC M hM.2.1 hUM s hs hMs i j hij
      refine ⟨s k, hs k, fun _ ↦ ⟨?_, ?_⟩⟩
      · apply real_eq_of_smul_eq_smul hik
        have hleft : matrixInclusionCell C A R Q i k * F =
            (a i : ℂ) • matrixInclusionCell C A R Q i k := by
          rw [hFa]
          exact matrixInclusionCell_mul_blockScalar C A R Q hCA a i k
        exact hleft.symm.trans hFi
      · apply real_eq_of_smul_eq_smul hjk
        have hright : matrixInclusionCell C E R QE j k * (U.valᴴ * F * U.val) =
            (a j : ℂ) • matrixInclusionCell C E R QE j k := by
          rw [hG]
          exact matrixInclusionCell_mul_blockScalar C E R QE hCE a j k
        exact hright.symm.trans hFj
    · exact ⟨1, one_pos, fun h ↦ (hij h).elim⟩
  choose t ht hformula using hcoord
  have hFproj (i : Fin Q.count) : Commute F (summandProjection A Q i) := by
    rw [hFa, summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockScalar_commutes A Q a _ (matrixStarBlockSupport_mem A Q i)
  have hGproj (j : Fin Q.count) : Commute (U.valᴴ * F * U.val) (summandProjection E QE j) := by
    rw [hG, summandProjection_eq_matrixStarBlockSupport]
    exact matrixStarBlockScalar_commutes E QE a _ (matrixStarBlockSupport_mem E QE j)
  have hlocal (i j : Fin Q.count) (hpos : 0 < medianOverlapWeight A E Q QE i j) :
      summandProjection A Q i * (U.valᴴ * F * U.val - F) * summandProjection E QE j =
        ((summandScale E QE j / (summandScale E QE j + t i j) -
          summandScale A Q i / (summandScale A Q i + t i j) : ℝ) : ℂ) •
            (summandProjection A Q i * summandProjection E QE j) := by
    have hFi : summandProjection A Q i * F = (a i : ℂ) • summandProjection A Q i := by
      rw [summandProjection_eq_matrixStarBlockSupport, hFa, matrixStarBlockScalar_block]
    have hGj : summandProjection E QE j * (U.valᴴ * F * U.val) =
        (a j : ℂ) • summandProjection E QE j := by
      rw [summandProjection_eq_matrixStarBlockSupport, hG, matrixStarBlockScalar_block]
    rw [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc (summandProjection A Q i) (U.valᴴ * F * U.val),
      (hGproj j).eq, hGj, hFi]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hscale, (hformula i j hpos).1,
      (hformula i j hpos).2, Complex.ofReal_sub, sub_smul]
  have hmean : ∑ i, ∑ j, medianOverlapWeight A E Q QE i j *
      (summandScale E QE j / (summandScale E QE j + t i j) -
        summandScale A Q i / (summandScale A Q i + t i j)) = 0 := by
    calc
      _ = ∑ i, ∑ j, medianOverlapWeight A E Q QE i j * (a j - a i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : 0 < medianOverlapWeight A E Q QE i j
        · rw [hscale, (hformula i j hij).1, (hformula i j hij).2]
        · have hw : medianOverlapWeight A E Q QE i j = 0 :=
            le_antisymm (le_of_not_gt hij) (medianOverlapWeight_nonneg A E Q QE i j)
          simp [hw]
      _ = 0 := median_unitary_conj_mean_zero A Q U a
  borelize ↥(unitary A)
  borelize ↥(unitary E)
  obtain ⟨μA, hμA, hμAinv⟩ := exists_unitary_haar_probability A
  obtain ⟨μE, hμE, hμEinv⟩ := exists_unitary_haar_probability E
  have hoverlap := blueprint_haar_overlap d A E Q QE μA μE hμA hμAinv hμE hμEinv
  obtain ⟨c, hc, hdefectE, hdefectA⟩ := hoverlap.1
  constructor
  · exact hsNorm_unitary_conj_boundedScale_le_sqrt_two_mul_of_haarDefect
      A Q U M μE c t ν hν hnear ht (fun i j ↦ (hc i j).2) hdefectE hmean hFproj hGproj hlocal
  · have hcenter := median_centered_unitary_abs_sum_le A Q U a
    have hreverse := median_unitary_reverse_near_of_common_median A Q U t a ν ht
      (fun i j hij ↦ (hformula i j hij).1) (fun i j hij ↦ (hformula i j hij).2) hnear hcenter
    simpa only [F, hFa] using hreverse

/-- Theorem 4.8, with no assumption on median comparison or central filtering. -/
theorem quantitative_normalization_unconditional : QuantitativeNormalization :=
  quantitative_normalization
    (central_filter Normalization.blueprint_one_sided_mixing Spectral.blueprint_energy_iteration)
    median_comparison

end PolyCounterexample.Blueprint
