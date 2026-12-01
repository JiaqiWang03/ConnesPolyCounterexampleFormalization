module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Squares
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem rawSquares_length : rawSquares.length = 3263 := by
  simp only [rawSquares, List.length_append, squares00_length, squares01_length,
    squares02_length, squares03_length, squares04_length, squares05_length,
    squares06_length, squares07_length, squares08_length, squares09_length,
    squares10_length, squares11_length, squares12_length, squares13_length,
    squares14_length, squares15_length]

/-- Access a raw square through the certificate's fixed finite indexing. -/
def rawSquare (i : Fin 3263) : RawSquare :=
  rawSquares.get (Fin.cast rawSquares_length.symm i)

/-- The rational weight of an indexed certificate square. -/
def weight (i : Fin 3263) : ℚ := (rawSquare i).weight

/-- The integer factor of an indexed certificate square. -/
def factor (i : Fin 3263) : CertificateWord →₀ ℤ := (rawSquare i).factor

theorem rawSquares_weights_positive : rawSquares.all (fun q ↦ decide (0 < q.weight)) = true := by
  simp only [rawSquares, List.all_append, squares00_weights_positive,
    squares01_weights_positive, squares02_weights_positive, squares03_weights_positive,
    squares04_weights_positive, squares05_weights_positive, squares06_weights_positive,
    squares07_weights_positive, squares08_weights_positive, squares09_weights_positive,
    squares10_weights_positive, squares11_weights_positive, squares12_weights_positive,
    squares13_weights_positive, squares14_weights_positive, squares15_weights_positive,
    Bool.and_self]

theorem weight_pos (i : Fin 3263) : 0 < weight i := by
  have h := rawSquares_weights_positive
  rw [List.all_eq_true] at h
  exact h (rawSquare i) (List.get_mem rawSquares (Fin.cast rawSquares_length.symm i))

/-- Every weight used by the short integer certificate is positive. -/
theorem weights_positive : ∀ i, 0 < weight i := weight_pos

end PolyCounterexample.Blueprint.ShortWitness
