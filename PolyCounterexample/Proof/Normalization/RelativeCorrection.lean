module

public import PolyCounterexample.Spec.RelativeCorrection
public import PolyCounterexample.Proof.Normalization.RelativeTransport
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d m n : ℕ} [NeZero d]

theorem unnormalized_rect_bound (X : Matrix (Fin m) (Fin n) ℂ) {c : ℝ}
    (h : rectHSNorm d X ≤ c) : rectHSNorm 1 X ≤ c * Real.sqrt d := by
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have he : rectHSNorm 1 X = rectHSNorm d X * Real.sqrt d := by
    simp only [rectHSNorm, Nat.cast_one, Real.sqrt_one, div_one]
    rw [div_mul_cancel₀ _ hd.ne']
  rw [he]
  exact mul_le_mul_of_nonneg_right h hd.le

/-- Construct the corrected relative representation from the cut polar intertwiners. -/
theorem relative_correction : RelativeCorrection := by
  intro d hd E A C ν hν hν₁ hEA hCE hCA
  obtain ⟨S⟩ := exists_matrixThomSpectralData A E C hCA hCE hν hEA
  obtain ⟨W, hWi, hWf, hWx, hWd, hWr⟩ := exists_relative_source_partial_isometry S hν hEA
  have hνd : 0 ≤ ν^2 * d := mul_nonneg (sq_nonneg ν) (Nat.cast_nonneg d)
  have hsqrt : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hWd' : rectHSNorm d (S.cutFrame * W - S.isometry) ≤ 8 * ν := by
    have h := mul_le_mul_of_nonneg_right hsqrt hν
    linarith
  have hZd : rectHSNorm d (S.cutFrame * S.cutPolar - S.isometry) ≤ 2 * ν := by
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    nlinarith [S.cutPolar_distance]
  have hRd : rectHSNorm d (S.cut - S.isometry * S.isometryᴴ) ≤ 2 * ν := by
    rw [rectHSNorm_sub_comm]
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    nlinarith [S.cut_distance_le, sq_nonneg ν]
  have hWmass : rectHSNorm d (1 - W * Wᴴ) ≤ 4 * ν := by
    apply partial_final_mass_bound W hWi (by positivity)
    have hD := (abs_le.mp S.dimension_error_absolute).2
    nlinarith
  have hZmass : rectHSNorm d (1 - S.cutPolar * S.cutPolarᴴ) ≤ 2 * ν := by
    apply partial_final_mass_bound S.cutPolar S.cutPolar_partialIsometry.1 (by positivity)
    have hD := (abs_le.mp S.dimension_error_absolute).2
    have hr := S.cutPolar_rank_lower
    nlinarith
  refine ⟨{
    ambientDim := d * (d * d)
    correctedDim := S.cut.rank
    correctedDim_pos := S.cut_rank_pos hν (by linarith)
    isometry := S.isometry
    isometry_gram := S.isometry_gram
    frame := S.cutFrame
    frame_gram := S.cutFrame_initial
    sourceRep := S.cutSourceRepresentation
    commutantRep := S.cutCommutantRepresentation
    representations_commute := S.cutRepresentations_commute
    W := W
    Z := S.cutPolar
    W_partial := ⟨hWi, hWf⟩
    Z_partial := S.cutPolar_partialIsometry
    projection_distance := ?_
    dimension_error := ?_
    W_distance := unnormalized_rect_bound _ (hWd'.trans (by linarith))
    W_rank := ?_
    Z_distance := unnormalized_rect_bound _ (hZd.trans (by linarith))
    Z_rank := ?_
    W_intertwines := fun x => (hWx x).symm
    Z_commutant_intertwines := fun y => (S.cutPolar_commutant_intertwines y).symm
    Z_common_intertwines := ?_
    source_transport := ?_
    intertwining_transport := ?_ }⟩
  · rw [S.cutFrame_final]
    exact unnormalized_rect_bound _ (hRd.trans (by linarith))
  · have hD := S.dimension_error_absolute
    nlinarith
  · nlinarith
  · have hr := S.cutPolar_rank_lower
    nlinarith
  · intro c hc
    exact (S.cutPolar_common_intertwines hCE ⟨c, hc⟩).symm
  · intro x hx
    letI : IsClosed (E : Set (CMatrix d)) := E.toSubalgebra.toSubmodule.closed_of_finiteDimensional
    have hy : matrixOpNorm (S.cutSourceRepresentation x) ≤ 1 :=
      (NonUnitalStarAlgHom.norm_apply_le S.cutSourceRepresentation x).trans hx
    have ht := relative_transport_bound S.cutFrame S.isometry W S.cutFrame_initial
      S.isometry_gram hWi (x : CMatrix d) (S.cutSourceRepresentation x) hx hy (hWx x)
    apply unnormalized_rect_bound
    linarith
  · intro x y hx hy hxy _
    have ht := relative_transport_bound S.cutFrame S.isometry S.cutPolar S.cutFrame_initial
      S.isometry_gram S.cutPolar_partialIsometry.1 x y hx hy hxy.symm
    apply unnormalized_rect_bound
    linarith

end PolyCounterexample.Normalization
