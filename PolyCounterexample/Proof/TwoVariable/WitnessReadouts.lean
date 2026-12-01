module

public import PolyCounterexample.Proof.TwoVariable.WitnessCells
public import PolyCounterexample.Proof.Quartic.FormalEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A] [StarModule ℚ A]

/-- The root symbol readout agrees with the corresponding witness dictionary value. -/
theorem witness_symbol_root (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (u : Symbol) :
    (evalPair witnessX (witnessY ds) (symbolReadout u)) 0 0 = ds u := by
  have he : (evalPair witnessX (witnessY ds) (symbolReadout u)) 0 0 = payloadSymbols (witnessPayload ds) u := by
    fin_cases u
    · exact witness_cell_root ds hs 0 1
    · exact witness_cell_root ds hs 0 2
    · exact witness_cell_root ds hs 0 3
    · exact witness_cell_root ds hs 0 4
    · exact witness_cell_root ds hs 0 5
    · exact witness_cell_root ds hs 1 2
    · exact witness_cell_root ds hs 1 3
    · exact witness_cell_root ds hs 1 4
    · exact witness_cell_root ds hs 1 5
    · exact witness_cell_root ds hs 2 3
    · exact witness_cell_root ds hs 2 4
    · exact witness_cell_root ds hs 2 5
    · exact witness_cell_root ds hs 3 4
    · exact witness_cell_root ds hs 3 5
    · exact witness_cell_root ds hs 4 5
    · exact witness_cell_root ds hs 0 0
    · exact witness_cell_root ds hs 1 1
    · exact witness_cell_root ds hs 2 2
    · exact witness_cell_root ds hs 3 3
    · exact witness_cell_root ds hs 4 4
    · exact witness_cell_root ds hs 5 5
    · change (evalPair witnessX (witnessY ds) (cell 0 6+cell 6 0)) 0 0 = _
      rw [map_add,Matrix.add_apply,witness_cell_root ds hs,witness_cell_root ds hs]
      rfl
  rw [he,payload_recovers]

/-- Every formal readout at the root agrees with the corresponding witness dictionary value. -/
theorem witness_formal_root (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u) (i : Fin 37) :
    (evalPair witnessX (witnessY ds) (formalReadout i)) 0 0 = formalValues ds i := by
  unfold formalReadout formalValues
  split
  · exact witness_symbol_root ds hs _
  · split
    · rw [pairEval_star _ _ witnessX_selfadjoint (witnessY_selfadjoint ds hs),
        Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,witness_symbol_root ds hs]
    · exact witness_symbol_root ds hs _

end PolyCounterexample.TwoVariable
