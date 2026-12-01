module

public import PolyCounterexample.Proof.OperatorAlgebra.SubgroupFourier
public import PolyCounterexample.Proof.OperatorAlgebra.GroupInclusion
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The regular star-algebra representation of a subgroup in the ambient group Hilbert space. -/
def subgroupRepresentation (H : Subgroup G) : GroupAlgebra H →⋆ₐ[ℂ] (GroupHilbert G →L[ℂ] GroupHilbert G) where
  __ := groupRegularAlong H.subtype
  map_star' := groupRegularAlong_star H.subtype

/-- A subgroup basis monomial maps to the corresponding scalar left translation. -/
theorem subgroupRepresentation_single (H : Subgroup G) (h : H) (c : ℂ) :
    subgroupRepresentation H (MonoidAlgebra.single h c) = c • leftRegular (h : G) := by
  change regularAlgebra (groupAlgebraMap H.subtype (MonoidAlgebra.single h c)) = _
  rw [groupAlgebraMap_single,regularAlgebra_single]
  rfl

/-- The image of a subgroup's group algebra under its regular representation. -/
def subgroupAlgebra (H : Subgroup G) : StarSubalgebra ℂ (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  (subgroupRepresentation H).range

/-- Left translations by subgroup elements belong to the represented subgroup algebra. -/
theorem leftRegular_mem_subgroupAlgebra (H : Subgroup G) (h : H) : leftRegular (h : G) ∈ subgroupAlgebra H := by
  refine ⟨MonoidAlgebra.single h 1,?_⟩
  change subgroupRepresentation H (MonoidAlgebra.single h 1) = _
  rw [subgroupRepresentation_single,one_smul]

/-- Every represented subgroup algebra is contained in the ambient group von Neumann algebra. -/
theorem subgroupAlgebra_le (H : Subgroup G) : subgroupAlgebra H ≤ (groupVonNeumann G).toStarSubalgebra := by
  rintro _ ⟨p,rfl⟩
  exact groupRegularAlong_mem H.subtype p

/-- Represented subgroup algebras are monotone in the subgroup. -/
theorem subgroupAlgebra_monotone : Monotone (subgroupAlgebra (G := G)) := by
  intro H K hHK T hT
  obtain ⟨p,rfl⟩ := hT
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | single h c =>
    change subgroupRepresentation H (MonoidAlgebra.single h c) ∈ subgroupAlgebra K
    rw [subgroupRepresentation_single]
    exact (subgroupAlgebra K).smul_mem (leftRegular_mem_subgroupAlgebra K ⟨h,hHK h.property⟩) c

/-- The represented algebra of a finite subgroup is finite-dimensional. -/
theorem subgroupAlgebra_finite (H : Subgroup G) [Fintype H] : FiniteDimensional ℂ (subgroupAlgebra H) :=
  inferInstanceAs (FiniteDimensional ℂ (LinearMap.range (subgroupRepresentation H).toLinearMap))

/-- Finite-subgroup Fourier approximation takes values in the represented subgroup algebra. -/
theorem subgroupFourier_mem_subgroupAlgebra (H : Subgroup G) [Fintype H]
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : subgroupFourier H T ∈ subgroupAlgebra H := by
  apply (subgroupAlgebra H).sum_mem
  intro h _
  exact (subgroupAlgebra H).smul_mem (leftRegular_mem_subgroupAlgebra H h) _

end PolyCounterexample.GroupModel
