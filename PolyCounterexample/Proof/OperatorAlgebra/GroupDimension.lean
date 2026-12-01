module

public import PolyCounterexample.Proof.OperatorAlgebra.ICCFactor
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The usual delta basis of the actual regular-representation Hilbert space. -/
def deltaHilbertBasis (G : Type*) : HilbertBasis G ℂ (GroupHilbert G) :=
  ⟨LinearIsometryEquiv.refl ℂ (GroupHilbert G)⟩

/-- The Hilbert basis is definitionally the family of delta vectors. -/
theorem deltaHilbertBasis_apply (g : G) : deltaHilbertBasis G g = delta g := rfl

/-- The delta vectors are linearly independent over the complex numbers. -/
theorem delta_linearIndependent : LinearIndependent ℂ (delta (G := G)) :=
  (deltaHilbertBasis G).orthonormal.linearIndependent

/-- The linear span of the delta vectors is dense in the group Hilbert space. -/
theorem delta_span_dense :
    closure (Submodule.span ℂ (Set.range (delta (G := G))) : Set (GroupHilbert G)) = Set.univ := by
  have h := (deltaHilbertBasis G).dense_span
  exact congrArg (fun S : Submodule ℂ (GroupHilbert G) => (S : Set (GroupHilbert G))) h

/-- The group Hilbert space is separable for a countable group. -/
instance groupHilbert_separable [Countable G] : TopologicalSpace.SeparableSpace (GroupHilbert G) := by
  apply TopologicalSpace.isSeparable_univ_iff.mp
  rw [← delta_span_dense (G := G)]
  exact (Set.countable_range (delta (G := G))).isSeparable.span.closure

/-- Left translations remain linearly independent as elements of the von Neumann algebra. -/
theorem leftRegular_linearIndependent :
    LinearIndependent ℂ (fun g : G => (⟨leftRegular g,leftRegular_mem g⟩ :
      (groupVonNeumann G).toStarSubalgebra)) := by
  let ev : (groupVonNeumann G).toStarSubalgebra →ₗ[ℂ] GroupHilbert G :=
    { toFun T := T.val (delta 1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply LinearIndependent.of_comp ev
  have he : (ev ∘ fun g : G => (⟨leftRegular g,leftRegular_mem g⟩ :
      (groupVonNeumann G).toStarSubalgebra)) = delta := by
    funext g
    change leftRegular g (delta 1) = delta g
    rw [leftRegular_delta,mul_one]
  rw [he]
  exact delta_linearIndependent

/-- The group von Neumann algebra of an infinite group is infinite-dimensional. -/
theorem groupVonNeumann_infiniteDimensional [Infinite G] :
    ¬ FiniteDimensional ℂ (groupVonNeumann G).toStarSubalgebra := by
  intro h
  haveI := h
  haveI := (leftRegular_linearIndependent (G := G)).finite
  exact not_finite G

end PolyCounterexample.GroupModel
