module

public import PolyCounterexample.Proof.Rigidity.BraidTransport

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate IntegerRelations ThomGame.Word

/-- Every short certificate uses only the twelve nonbraid input relators. -/
theorem checked_integer_step {G : Type*} [Group G] (L : InvariantLength G)
    (U : Fin 6 → G) (ε : ℝ)
    (h : ∀ i : Fin 15, i.val < 12 → L.value (eval U (relator i)) ≤ ε)
    (rule : Rule) (hr : rule.relation.val < 12) (position : ℕ) (w w' : SignedWord)
    (hm : ruleMatches rule position w = true) (hw : replace rule position w = w') :
    L.dist (eval U w) (eval U w') ≤ ε := by
  simpa only [hw, L.dist_comm] using
    replace_error_of L U ε rule (h rule.relation hr) position w hm

end PolyCounterexample.Rigidity
