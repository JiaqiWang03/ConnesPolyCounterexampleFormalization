module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteTrace
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The canonical trace is a vector functional and is continuous for the weak operator topology. -/
theorem regularTrace_WOT_continuous :
    Continuous (fun T : GroupHilbert G →WOT[ℂ] GroupHilbert G => regularTrace T.toCLM) := by
  change Continuous (fun T : GroupHilbert G →WOT[ℂ] GroupHilbert G =>
    inner ℂ (delta (1 : G)) (T (delta 1)))
  exact ContinuousLinearMapWOT.continuous_inner_apply continuous_id _ _

/-- Centralizer sets are closed in the weak operator topology. -/
theorem WOT_centralizer_closed (S : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :
    IsClosed {T : GroupHilbert G →WOT[ℂ] GroupHilbert G | T.toCLM ∈ Set.centralizer S} := by
  have he : {T : GroupHilbert G →WOT[ℂ] GroupHilbert G | T.toCLM ∈ Set.centralizer S} =
      Set.centralizer (ContinuousLinearMapWOT.ofCLM '' S) := by
    ext T
    constructor
    · intro h A hA
      obtain ⟨B,hB,rfl⟩ := hA
      apply ContinuousLinearMapWOT.toCLM_injective
      exact h B hB
    · intro h B hB
      exact congrArg ContinuousLinearMapWOT.toCLM (h _ ⟨B,hB,rfl⟩)
  rw [he]
  exact Set.isClosed_centralizer _

/-- The chosen bicommutant is a weakly closed operator algebra. -/
theorem groupVonNeumann_WOT_closed :
    IsClosed {T : GroupHilbert G →WOT[ℂ] GroupHilbert G | T.toCLM ∈ groupVonNeumann G} := by
  have he : {T : GroupHilbert G →WOT[ℂ] GroupHilbert G | T.toCLM ∈ groupVonNeumann G} =
      {T : GroupHilbert G →WOT[ℂ] GroupHilbert G |
        T.toCLM ∈ Set.centralizer (Set.centralizer
          ((groupVonNeumann G) : Set (GroupHilbert G →L[ℂ] GroupHilbert G)))} := by
    rw [(groupVonNeumann G).centralizer_centralizer]
    rfl
  rw [he]
  exact WOT_centralizer_closed _

end PolyCounterexample.GroupModel
