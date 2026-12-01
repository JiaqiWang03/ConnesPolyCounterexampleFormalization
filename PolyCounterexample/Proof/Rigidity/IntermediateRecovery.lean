module

public import PolyCounterexample.Proof.Rigidity.MovedCompression
public import PolyCounterexample.Proof.Rigidity.FiniteRootRecovery
public import PolyCounterexample.Proof.Rigidity.CentralizationRecovery
public import PolyCounterexample.Proof.Rigidity.FullRelationsAssembly
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Analysis ThomGame.Word Certificate

/-- Lemma 5.6 with the fixed seventeen tests and all 97 original conclusions. -/
theorem intermediate_relation_recovery : IntermediateRelationRecovery := by
  intro n _ x a t z q ε hq hqt hqz ht hε h
  let U := UnitaryReadout.full x a t z q
  let L := matrixInvariantLength n
  have hbudget : 331*ε ≤ (2:ℝ)^13*ε := by norm_num; linarith
  apply FullRelations.defects_of_components U ((2:ℝ)^13*ε)
  · intro R hR
    exact (finite_roots_from_intermediate x a t z q hε ht hq hqt hqz h R hR).trans
      (by norm_num; linarith)
  · intro i
    exact (integer_from_intermediate x a t z q hε ht hq hqt h i).trans
      (by norm_num; linarith)
  · intro j g
    by_cases hg : FullRelations.basic g = FullRelations.z (FullRelations.actionPair j).2
    · rw [if_pos hg, hg]
      have he := moved_compression_from_intermediate x a t z q hε ht hq hqt hqz h j
      rw [unitaryDist_eq_length] at he ⊢
      have hi := L.dist_mul_right
        (U (FullRelations.actionGenerator j)*U (FullRelations.z (FullRelations.actionPair j).2)*
          (U (FullRelations.actionGenerator j))⁻¹)
        (eval U (FullRelations.targetWord j)) (U (FullRelations.actionGenerator j))
      simp only [inv_mul_cancel_right] at hi
      exact hi.trans_le (he.trans hbudget)
    · rw [if_neg hg]
      exact (fixed_compression_from_intermediate x a t z q hε ht hq hqt hqz h j g hg).trans
        (by norm_num; linarith)
  · intro g
    exact (centralization_from_intermediate x a t z q hε hq hqt h g).trans
      (by norm_num; linarith)

/-- The dictionary makes the new relation exact, even at zero tolerance. -/
theorem intermediate_relation_recovery98 : IntermediateRelationRecovery98 := by
  intro n _ x a t z q ε hq hqt hqz ht hε h
  refine FullRelations.defects98_iff.mpr
    ⟨intermediate_relation_recovery n x a t z q ε hq hqt hqz ht hε h, ?_⟩
  change unitaryDist ((t ^ 3) ^ 2) 1 ≤ (2:ℝ)^13 * ε
  rw [← pow_mul, show 3 * 2 = 6 by decide, ht, unitaryDist_self]
  positivity

end PolyCounterexample.Rigidity
