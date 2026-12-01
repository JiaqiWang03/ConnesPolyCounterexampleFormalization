module

public import PolyCounterexample.Proof.OperatorAlgebra.RegularTrace

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The regular-representation Hilbert space contains the nonzero vector `delta 1`. -/
instance groupHilbertNontrivial : Nontrivial (GroupHilbert G) := by
  refine ⟨⟨delta 1,0,?_⟩⟩
  intro h
  have he := congrArg (fun v : GroupHilbert G => v 1) h
  simpa using he

/-- The canonical trace commutes with the adjoint. -/
theorem regularTrace_star (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    regularTrace (star T) = star (regularTrace T) := by
  change inner ℂ (delta 1) ((star T) (delta 1)) = star (inner ℂ (delta 1) (T (delta 1)))
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm (𝕜 := ℂ) (T (delta 1)) (delta (1:G))).symm

end PolyCounterexample.GroupModel
