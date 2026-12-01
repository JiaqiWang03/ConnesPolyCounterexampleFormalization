module

public import ThomGame.Analysis.MatrixNearInclusion
public import ThomGame.Analysis.RectangularHilbertSchmidt

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis Matrix

/-- The actual finite-dimensional objects in Corollary 4.4. `frame` identifies
`ℂ^correctedDim` with RK inside `ℂ^ambientDim`; thus R = frame * frameᴴ.
`rectHSNorm 1` is the unnormalized Hilbert–Schmidt norm in the paper. -/
structure RelativeCorrectionData {d : ℕ} (E A C : StarSubalgebra ℂ (CMatrix d)) (ν : ℝ) where
  ambientDim : ℕ
  correctedDim : ℕ
  correctedDim_pos : 0 < correctedDim
  isometry : Matrix (Fin ambientDim) (Fin d) ℂ
  isometry_gram : isometryᴴ * isometry = 1
  frame : Matrix (Fin ambientDim) (Fin correctedDim) ℂ
  frame_gram : frameᴴ * frame = 1
  sourceRep : E →⋆ₐ[ℂ] CMatrix correctedDim
  commutantRep : StarSubalgebra.centralizer ℂ (A : Set (CMatrix d)) →⋆ₐ[ℂ] CMatrix correctedDim
  representations_commute : ∀ x y, sourceRep x * commutantRep y = commutantRep y * sourceRep x
  W : Matrix (Fin correctedDim) (Fin d) ℂ
  Z : Matrix (Fin correctedDim) (Fin d) ℂ
  W_partial : IsStarProjection (Wᴴ * W) ∧ IsStarProjection (W * Wᴴ)
  Z_partial : IsStarProjection (Zᴴ * Z) ∧ IsStarProjection (Z * Zᴴ)
  projection_distance : rectHSNorm 1 (frame * frameᴴ - isometry * isometryᴴ) ≤ 6 * ν * Real.sqrt d
  dimension_error : |(correctedDim : ℝ) - d| ≤ 32 * ν^2 * d
  W_distance : rectHSNorm 1 (frame * W - isometry) ≤ 12 * ν * Real.sqrt d
  W_rank : (d : ℝ) - W.rank ≤ 32 * ν^2 * d
  Z_distance : rectHSNorm 1 (frame * Z - isometry) ≤ 16 * ν * Real.sqrt d
  Z_rank : (d : ℝ) - Z.rank ≤ 64 * ν^2 * d
  W_intertwines : ∀ x : E, W * (x : CMatrix d) = sourceRep x * W
  Z_commutant_intertwines : ∀ y : StarSubalgebra.centralizer ℂ (A : Set (CMatrix d)),
    Z * (y : CMatrix d) = commutantRep y * Z
  Z_common_intertwines : ∀ c : E, (c : CMatrix d) ∈ C → Z * (c : CMatrix d) = sourceRep c * Z
  source_transport : ∀ x : E, matrixOpNorm (x : CMatrix d) ≤ 1 →
    rectHSNorm 1 (frame * sourceRep x * frameᴴ - isometry * (x : CMatrix d) * isometryᴴ) ≤
      32 * ν * Real.sqrt d
  intertwining_transport : ∀ (x : CMatrix d) (y : CMatrix correctedDim),
    matrixOpNorm x ≤ 1 → matrixOpNorm y ≤ 1 →
    Z * x = y * Z → Z * xᴴ = yᴴ * Z →
    rectHSNorm 1 (frame * y * frameᴴ - isometry * x * isometryᴴ) ≤ 64 * ν * Real.sqrt d

/-- Corollary 4.4, with its original constants and unnormalized HS bounds. -/
def RelativeCorrection : Prop :=
  ∀ (d : ℕ) [NeZero d] (E A C : StarSubalgebra ℂ (CMatrix d)) (ν : ℝ),
    0 ≤ ν → ν ≤ 1/8 → MatrixNearInclusion E A ν → C ≤ E → C ≤ A →
    Nonempty (RelativeCorrectionData E A C ν)

end PolyCounterexample
