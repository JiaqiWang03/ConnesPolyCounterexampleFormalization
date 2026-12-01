module

public import PolyCounterexample.Proof.Certificates.IntegerData.Grouping
public import PolyCounterexample.Proof.Spectral.GramPositivity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open Certificate.IntegerData
open scoped BigOperators

/-- A normalized entry of the certificate's square decomposition. -/
def squareCoefficient (r i : Fin 121) : ℝ :=
  ((squares.get r.val).get i.val : ℝ) / squareDenominator

/-- A normalized entry of the certificate Gram matrix. -/
def gramCoefficient (i j : Fin 121) : ℝ :=
  (gramEntries.get (i.val * 121 + j.val) : ℝ) / residualDenominator

theorem gram_coefficient_eq (i j : Fin 121) :
    gramCoefficient i j = ∑ r, squareCoefficient r i * squareCoefficient r j := by
  simp only [gramCoefficient, gram_entry_eq, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  dsimp [squareCoefficient]
  norm_num [squareDenominator, residualDenominator]
  ring

/-- The certificate Gram form is nonnegative on every Hilbert-space family. -/
theorem certificate_gram_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin 121 → H) :
    0 ≤ ∑ i, ∑ j, gramCoefficient i j * (inner ℂ (v i) (v j)).re := by
  simp only [gram_coefficient_eq]
  exact gram_squares_nonneg squareCoefficient v

theorem difference_coefficient_eq (i j : Fin 121) :
    normalizedDifferenceCoefficient ⟨i.val * 121 + j.val, by omega⟩ =
      (deltaCoefficient i.val : ℝ) * (deltaCoefficient j.val : ℝ) -
      (701 / 2500 : ℝ) * (laplacianGram i.val j.val : ℝ) - gramCoefficient i j := by
  have hd : (i.val * 121 + j.val) / 121 = i.val := by omega
  have hm : (i.val * 121 + j.val) % 121 = j.val := by omega
  simp only [normalizedDifferenceCoefficient, differenceCoefficient, hd, hm,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, gramCoefficient]
  norm_num [residualDenominator, gapNumerator]
  ring

end PolyCounterexample.Spectral
