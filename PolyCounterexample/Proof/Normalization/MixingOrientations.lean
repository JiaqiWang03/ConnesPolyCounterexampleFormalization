module

public import PolyCounterexample.Spec.SectionFour

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Blueprint

/-- Reversing all steps leaves the symmetric filter unchanged. -/
theorem matrixLazyMarkov_inverse_tuple {d m : ℕ} (V : Fin m → UnitaryMatrix d) :
    matrixLazyMarkov (fun j ↦ (V j)⁻¹) = matrixLazyMarkov V := by
  unfold matrixLazyMarkov
  simp_rw [inv_inv]
  congr 2
  exact Finset.sum_congr rfl (fun j _ ↦ add_comm _ _)

/-- A forward estimate for every tuple also bounds the backward walk for the same filter. -/
theorem oneSidedMixing_of_forward
    (h : ∀ (d m : ℕ) [NeZero d] [NeZero m] (V : Fin m → UnitaryMatrix d)
      (lam r : ℝ), 0 < lam → lam < 1 → 0 ≤ r → MatrixSpectralInput V lam r →
      ∀ l n : ℕ, 1 ≤ l → 1 ≤ n →
        matrixMixedNorm (forwardAverage V ^ n - matrixLazyMarkov V ^ l) ≤
          mixingError lam r l n) : OneSidedMixing := by
  intro d m _ _ V lam r hpos hlt hr hin l n hl hn
  apply max_le (h d m V lam r hpos hlt hr hin l n hl hn)
  have hinv : MatrixSpectralInput (fun j ↦ (V j)⁻¹) lam r := by
    simpa only [MatrixSpectralInput, matrixMarkovDefect, matrixLazyMarkov_inverse_tuple]
      using hin
  simpa only [matrixLazyMarkov_inverse_tuple] using
    h d m (fun j ↦ (V j)⁻¹) lam r hpos hlt hr hinv l n hl hn

end PolyCounterexample.Normalization
