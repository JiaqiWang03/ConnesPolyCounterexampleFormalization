module

public import PolyCounterexample.Spec.RetainedFullRecovery
public import PolyCounterexample.Proof.Rigidity.IntermediateRecovery
public import PolyCounterexample.Proof.Rigidity.RetainedToIntermediate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

/-- Recover all 97 full relations from the retained tests. -/
theorem retained_full_recovery : RetainedFullRecovery := by
  intro n _ s a t z q ε hs hq hqt hqz ht hqs hε h
  have hi := retained_to_intermediate n s a t z q ε hs hq hqt hqz ht hqs hε h
  have he := intermediate_relation_recovery n (s*z*s) a t z q (3*ε)
    hq hqt hqz ht (by linarith) (fun i _ => hi i)
  convert he using 1 <;> ring

/-- Recover the retained intermediate tests and all 98 full relations. -/
theorem retained_full_recovery98 : RetainedFullRecovery98 := by
  intro n _ s a t z q ε hs hq hqt hqz ht hqs hε h
  have hi := retained_to_intermediate n s a t z q ε hs hq hqt hqz ht hqs hε h
  refine ⟨?_, hi⟩
  have he := intermediate_relation_recovery98 n (s*z*s) a t z q (3*ε)
    hq hqt hqz ht (by linarith) (fun i _ ↦ hi i)
  convert he using 1 <;> ring

end PolyCounterexample.Rigidity
