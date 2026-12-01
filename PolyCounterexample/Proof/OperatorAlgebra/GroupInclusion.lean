module

public import PolyCounterexample.Spec.GroupRepresentation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G H : Type*} [Group G] [Group H]

/-- A group homomorphism maps a single group-algebra term to the corresponding single term. -/
theorem groupAlgebraMap_single (f : G →* H) (g : G) (c : ℂ) :
    groupAlgebraMap f (MonoidAlgebra.single g c) = MonoidAlgebra.single (f g) c :=
  MonoidAlgebra.mapDomain_single

/-- Extension of a group homomorphism to group algebras respects the involution. -/
theorem groupAlgebraMap_star (f : G →* H) (p : GroupAlgebra G) :
    groupAlgebraMap f (star p) = star (groupAlgebraMap f p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp only [star_zero,map_zero]
  | add p q hp hq => simp only [star_add,map_add,hp,hq]
  | single g c =>
    change groupAlgebraMap f (groupAdjoint (MonoidAlgebra.single g c)) = _
    rw [groupAdjoint_single,groupAlgebraMap_single,groupAlgebraMap_single]
    change _ = groupAdjoint (MonoidAlgebra.single (f g) c)
    rw [groupAdjoint_single,map_inv]

/-- An injective group homomorphism preserves the canonical group-algebra trace. -/
theorem groupAlgebraMap_trace (f : G →* H) (hf : Function.Injective f) (p : GroupAlgebra G) :
    groupTrace (groupAlgebraMap f p) = groupTrace p := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero,groupTrace_zero]
  | add p q hp hq => simp only [map_add,groupTrace_add,hp,hq]
  | single g c =>
    rw [groupAlgebraMap_single,groupTrace_single,groupTrace_single]
    have he : f g = 1 ↔ g = 1 := by rw [← f.map_one,hf.eq_iff]
    simp only [he]

/-- Every represented group-algebra element lies in the group von Neumann algebra. -/
theorem regularAlgebra_mem_groupVonNeumann (p : GroupAlgebra G) :
    regularAlgebra p ∈ groupVonNeumann G := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | single g c => rw [regularAlgebra_single]; exact (groupVonNeumann G).smul_mem (leftRegular_mem g) c

/-- The regular representation along a group homomorphism lands in the target group von Neumann algebra. -/
theorem groupRegularAlong_mem (f : G →* H) (p : GroupAlgebra G) :
    groupRegularAlong f p ∈ groupVonNeumann H := regularAlgebra_mem_groupVonNeumann _

/-- The regular representation along a group homomorphism respects the involution. -/
theorem groupRegularAlong_star (f : G →* H) (p : GroupAlgebra G) :
    groupRegularAlong f (star p) = star (groupRegularAlong f p) := by
  change regularAlgebra (groupAlgebraMap f (star p)) = _
  rw [groupAlgebraMap_star,regularAlgebra_star]
  rfl

/-- Along an injective group homomorphism, the operator trace agrees with the group-algebra trace. -/
theorem groupRegularAlong_trace (f : G →* H) (hf : Function.Injective f) (p : GroupAlgebra G) :
    regularTrace (groupRegularAlong f p) = groupTrace p := by
  change regularTrace (regularAlgebra (groupAlgebraMap f p)) = _
  rw [regularTrace_algebra,groupAlgebraMap_trace f hf]

end PolyCounterexample.GroupModel
