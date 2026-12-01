module

public import PolyCounterexample.Proof.Quartic.SchattenFour
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace
variable {d : ℕ} [NeZero d]

/-- The fifteen error monomials in the expansion of a perturbed four-factor product. -/
def fourErrorTerms (U E : Fin 4 → CMatrix d) : Fin 15 → CMatrix d :=
  ![E 0*U 1*U 2*U 3,U 0*E 1*U 2*U 3,U 0*U 1*E 2*U 3,U 0*U 1*U 2*E 3,
    E 0*E 1*U 2*U 3,E 0*U 1*E 2*U 3,E 0*U 1*U 2*E 3,
    U 0*E 1*E 2*U 3,U 0*E 1*U 2*E 3,U 0*U 1*E 2*E 3,
    E 0*E 1*E 2*U 3,E 0*E 1*U 2*E 3,E 0*U 1*E 2*E 3,U 0*E 1*E 2*E 3,
    E 0*E 1*E 2*E 3]

/-- The two- and four-norm weights assigned to the fifteen error monomials. -/
def fourErrorWeights (α β : ℝ) : Fin 15 → ℝ :=
  ![α,α,α,α,α^2,α^2,α^2,α^2,α^2,α^2,α*β^2,α*β^2,α*β^2,α*β^2,β^4]

theorem fourError_expansion (U E : Fin 4 → CMatrix d) :
    (U 0+E 0)*(U 1+E 1)*(U 2+E 2)*(U 3+E 3)-U 0*U 1*U 2*U 3 =
      ∑ i, fourErrorTerms U E i := by
  simp only [Fin.sum_univ_succ,fourErrorTerms,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero]
  noncomm_ring

theorem fourError_weight_sum (α β : ℝ) : ∑ i, fourErrorWeights α β i = 4*α+6*α^2+4*α*β^2+β^4 := by
  simp only [Fin.sum_univ_succ,fourErrorWeights,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Fin.sum_univ_zero,add_zero]
  ring

theorem fourError_bound (U E : Fin 4 → CMatrix d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hU : ∀ i, matrixOpNorm (U i) ≤ 1) (hE : ∀ i, hsNorm (E i) ≤ α)
    (hE4 : ∀ i, schattenFour (E i) ≤ β) (i : Fin 15) :
    ‖τ (fourErrorTerms U E i)‖ ≤ fourErrorWeights α β i := by
  fin_cases i
  · exact trace_four_one_error _ _ _ _ (hE 0) (hU 1) (hU 2) (hU 3)
  · change ‖τ (U 0*E 1*U 2*U 3)‖ ≤ α
    rw [trace_four_rotate]
    exact trace_four_one_error _ _ _ _ (hE 1) (hU 2) (hU 3) (hU 0)
  · change ‖τ (U 0*U 1*E 2*U 3)‖ ≤ α
    rw [trace_four_rotate,trace_four_rotate]
    exact trace_four_one_error _ _ _ _ (hE 2) (hU 3) (hU 0) (hU 1)
  · change ‖τ (U 0*U 1*U 2*E 3)‖ ≤ α
    rw [← trace_four_rotate (E 3) (U 0) (U 1) (U 2)]
    exact trace_four_one_error _ _ _ _ (hE 3) (hU 0) (hU 1) (hU 2)
  · exact trace_four_two_adjacent _ _ _ _ hα (hE 0) (hE 1) (hU 2) (hU 3)
  · exact trace_four_two_alternating _ _ _ _ hα (hE 0) (hU 1) (hE 2) (hU 3)
  · change ‖τ (E 0*U 1*U 2*E 3)‖ ≤ α^2
    rw [← trace_four_rotate (E 3) (E 0) (U 1) (U 2)]
    exact trace_four_two_adjacent _ _ _ _ hα (hE 3) (hE 0) (hU 1) (hU 2)
  · change ‖τ (U 0*E 1*E 2*U 3)‖ ≤ α^2
    rw [trace_four_rotate]
    exact trace_four_two_adjacent _ _ _ _ hα (hE 1) (hE 2) (hU 3) (hU 0)
  · change ‖τ (U 0*E 1*U 2*E 3)‖ ≤ α^2
    rw [trace_four_rotate]
    exact trace_four_two_alternating _ _ _ _ hα (hE 1) (hU 2) (hE 3) (hU 0)
  · change ‖τ (U 0*U 1*E 2*E 3)‖ ≤ α^2
    rw [trace_four_rotate,trace_four_rotate]
    exact trace_four_two_adjacent _ _ _ _ hα (hE 2) (hE 3) (hU 0) (hU 1)
  · exact trace_four_three_errors _ _ _ _ hα hβ (hE4 0) (hE4 1) (hE 2) (hU 3)
  · change ‖τ (E 0*E 1*U 2*E 3)‖ ≤ α*β^2
    rw [← trace_four_rotate (E 3) (E 0) (E 1) (U 2)]
    exact trace_four_three_errors _ _ _ _ hα hβ (hE4 3) (hE4 0) (hE 1) (hU 2)
  · change ‖τ (E 0*U 1*E 2*E 3)‖ ≤ α*β^2
    rw [trace_four_rotate,trace_four_rotate]
    exact trace_four_three_errors _ _ _ _ hα hβ (hE4 2) (hE4 3) (hE 0) (hU 1)
  · change ‖τ (U 0*E 1*E 2*E 3)‖ ≤ α*β^2
    rw [trace_four_rotate]
    exact trace_four_three_errors _ _ _ _ hα hβ (hE4 1) (hE4 2) (hE 3) (hU 0)
  · change ‖τ (E 0*E 1*E 2*E 3)‖ ≤ β^4
    refine (trace_product_four _ _ _ _).trans ?_
    calc
      _ ≤ β*β*β*β := by
        gcongr <;> first | exact schattenFour_nonnegative _ | exact hE4 _
      _ = _ := by ring

/-- Lemma A.5, retaining the exact constants 4, 6, 4, 1. -/
theorem four_factor_perturbation (B U E : Fin 4 → CMatrix d) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hB : ∀ i, B i = U i+E i)
    (hU : ∀ i, matrixOpNorm (U i) ≤ 1) (hE : ∀ i, hsNorm (E i) ≤ α)
    (hE4 : ∀ i, schattenFour (E i) ≤ β) :
    ‖τ (B 0*B 1*B 2*B 3-U 0*U 1*U 2*U 3)‖ ≤ 4*α+6*α^2+4*α*β^2+β^4 := by
  simp only [hB]
  rw [fourError_expansion,normalizedTrace_sum,← fourError_weight_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => fourError_bound U E hα hβ hU hE hE4 i))

end PolyCounterexample.Quartic
