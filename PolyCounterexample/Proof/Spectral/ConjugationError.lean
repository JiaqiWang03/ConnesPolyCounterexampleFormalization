module

public import ThomGame.Analysis.MatrixUnitaryConjugation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator

/-- Bound the Hilbert--Schmidt error between two unitary conjugations. -/
theorem conjugation_error {d : ℕ} (U V : UnitaryMatrix d) (X : CMatrix d) :
    hsNorm (matrixUnitaryConjugation U X - matrixUnitaryConjugation V X) ≤
      2 * unitaryDist U V * matrixOpNorm X := by
  have he : matrixUnitaryConjugation U X - matrixUnitaryConjugation V X =
      (U.val - V.val) * X * (U⁻¹).val + V.val * (X * ((U⁻¹).val - (V⁻¹).val)) := by
    simp only [matrixUnitaryConjugation_apply, Matrix.UnitaryGroup.inv_val]
    noncomm_ring
  have hinv : hsNorm ((U⁻¹).val - (V⁻¹).val) = unitaryDist U V := by
    change hsNorm (star U.val - star V.val) = _
    rw [← star_sub]
    exact hsNorm_conjTranspose _
  rw [he]
  calc
    _ ≤ hsNorm ((U.val - V.val) * X * (U⁻¹).val) +
        hsNorm (V.val * (X * ((U⁻¹).val - (V⁻¹).val))) := hsNorm_add_le _ _
    _ = hsNorm ((U.val - V.val) * X) + hsNorm (X * ((U⁻¹).val - (V⁻¹).val)) := by
      rw [hsNorm_mul_unitary, hsNorm_unitary_mul]
    _ ≤ hsNorm (U.val - V.val) * matrixOpNorm X +
        matrixOpNorm X * hsNorm ((U⁻¹).val - (V⁻¹).val) :=
      add_le_add (hsNorm_mul_le_right _ _) (hsNorm_mul_le_left _ _)
    _ = 2 * unitaryDist U V * matrixOpNorm X := by rw [hinv]; unfold unitaryDist; ring

end PolyCounterexample.Spectral
