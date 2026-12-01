module

public import PolyCounterexample.Proof.Algebra.Polynomial

public section
namespace PolyCounterexample.Checked

/-- The fixed polynomial is Hermitian, has 33 supporting words, and has degree 72. -/
theorem f_structure : IsHermitian f ∧ f.coeff.support.card = 33 ∧ totalDegree f = 72 :=
  ⟨polynomial_hermitian M, polynomial_support_card M M_pos, polynomial_degree M M_pos⟩

/-- The support and penalty words satisfy the stated cardinality and length audit. -/
theorem word_audit : supportWords.Nodup ∧ supportWords.length = 33 ∧
    (supportWords.map List.length).sum = 716 ∧
    (∀ i : Fin 6, ∃ w ∈ penaltyWords, i ∈ w) ∧
    (∀ w ∈ penaltyWords, w.length ≤ 72) :=
  ⟨supportWords_nodup, supportWords_length, supportWords_total_length,
    variables_occur, penaltyWords_length_le⟩

end PolyCounterexample.Checked
