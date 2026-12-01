module

public import PolyCounterexample.Spec.Words
public import Mathlib.Data.List.MinMax
import Mathlib.Tactic.FinCases

@[expose] public section

namespace PolyCounterexample

/-- The certificate contains exactly 15 penalty words. -/
theorem penaltyWords_length : penaltyWords.length = 15 := by decide

/-- The signal word `omega` has length 36. -/
theorem omega_length : omega.length = 36 := by decide

/-- The declared support words are pairwise distinct. -/
theorem supportWords_nodup : supportWords.Nodup := by decide

/-- The fixed polynomial has 33 declared support words. -/
theorem supportWords_length : supportWords.length = 33 := by decide

/-- The maximum declared support-word length is 72. -/
theorem supportWords_max_length : (supportWords.map List.length).maximum = (72 : WithBot ℕ) := by decide

/-- The declared support-word lengths sum to 716. -/
theorem supportWords_total_length : (supportWords.map List.length).sum = 716 := by decide

/-- Every one of the six variables occurs in at least one penalty word. -/
theorem variables_occur : ∀ i : Fin 6, ∃ w ∈ penaltyWords, i ∈ w := by
  intro i
  fin_cases i
  · exact ⟨u2, by decide, by decide⟩
  · exact ⟨u4, by decide, by decide⟩
  · exact ⟨u4, by decide, by decide⟩
  · exact ⟨u1, by decide, by decide⟩
  · exact ⟨u8, by decide, by decide⟩
  · exact ⟨u1, by decide, by decide⟩

/-- Every penalty word has length at most 72. -/
theorem penaltyWords_length_le : ∀ w ∈ penaltyWords, w.length ≤ 72 := by decide

end PolyCounterexample
