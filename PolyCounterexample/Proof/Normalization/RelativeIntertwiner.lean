module

public import PolyCounterexample.Proof.Normalization.PolarIsometryApproximation
public import ThomGame.Analysis.MatrixThomExactIntertwiner
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d : ℕ} [NeZero d] {A E C : StarSubalgebra ℂ (CMatrix d)} {ν : ℝ}

/-- Polar correction of the averaged exact source intertwiner, on the actual cut range. -/
theorem exists_relative_source_partial_isometry (S : MatrixThomSpectralData A E C ν)
    (hν : 0 ≤ ν) (hEA : MatrixNearInclusion E A ν) :
    ∃ W : Matrix (Fin S.cut.rank) (Fin d) ℂ,
      IsStarProjection (Wᴴ * W) ∧ IsStarProjection (W * Wᴴ) ∧
      (∀ x : E, S.cutSourceRepresentation x * W = W * (x : CMatrix d)) ∧
      rectHSNorm d (S.cutFrame * W - S.isometry) ≤ 4 * Real.sqrt 2 * ν ∧
      (d : ℝ) - 8 * ν^2 * d ≤ W.rank := by
  obtain ⟨T, _, hRT, hT, hd, hr⟩ := S.exists_exact_intertwiner_in_dilation hν hEA
  let U := matrixRectPolar T
  have hRU : S.cut * U = U := by
    dsimp only [U, matrixRectPolar]
    rw [← Matrix.mul_assoc, hRT]
  have hFU : (S.cutFrame * S.cutFrameᴴ) * U = U := by rwa [S.cutFrame_final]
  have hUi : IsStarProjection (Uᴴ * U) := matrixRectPolar_initial_projection T
  have hUW (x : E) : S.sourceRep (x : CMatrix d) * U = U * (x : CMatrix d) := by
    apply Eq.symm
    apply matrixRectPolar_exact_intertwining
    · exact (hT x).symm
    · have hs := hT (star x)
      change S.sourceRep (star (x : CMatrix d)) * T = T * star (x : CMatrix d) at hs
      rw [map_star] at hs
      exact hs.symm
  refine ⟨S.cutFrameᴴ * U, (matrixFrame_supported_partialIsometry _ _ hFU hUi).1,
    (matrixFrame_supported_partialIsometry _ _ hFU hUi).2, ?_, ?_, ?_⟩
  · intro x
    exact matrixFrame_supported_exact_intertwining S.cutFrame U hFU _ _ (hUW x)
  · rw [matrixFrame_supported_lift S.cutFrame U hFU]
    have hp := polar_isometry_distance d T S.isometry S.isometry_gram
    change rectHSNorm d (U - S.isometry) ≤ _ at hp
    linarith
  · rw [matrixFrame_supported_rank S.cutFrame U hFU, matrixRectPolar_rank]
    exact hr

end PolyCounterexample.Normalization
