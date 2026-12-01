module

public import PolyCounterexample.Proof.OperatorAlgebra.HilbertInclusion
public import PolyCounterexample.Proof.Algebra.FinitaryPermutations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {I G : Type*}
local instance finiteProjectionDecEqG : DecidableEq G := Classical.decEq G

/-- A Hilbert inclusion is a contraction. -/
theorem hilbertInclusion_norm_le (f : I → G) (hf : Function.Injective f) :
    ‖(hilbertInclusion f hf).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖hilbertInclusion f hf v‖ ≤ 1*‖v‖
  rw [(hilbertInclusion f hf).norm_map,one_mul]

/-- Coordinate projection is a contraction. -/
theorem coordinateProjection_norm_le (f : I → G) (hf : Function.Injective f) :
    ‖coordinateProjection f hf‖ ≤ 1 := by
  have hi := hilbertInclusion_norm_le f hf
  unfold coordinateProjection
  apply ContinuousLinearMap.opNorm_comp_le _ _ |>.trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  nlinarith [norm_nonneg (hilbertInclusion f hf).toContinuousLinearMap]

/-- On finitely many coordinates, coordinate projection is the corresponding sum of delta vectors. -/
theorem coordinateProjection_finite [Fintype I] (f : I → G) (hf : Function.Injective f)
    (v : GroupHilbert G) :
    coordinateProjection f hf v = ∑ i, lp.single (E := fun _ : G => ℂ) 2 (f i) (v (f i)) := by
  classical
  change (coordinate_orthogonal f hf).linearIsometry ((hilbertInclusion f hf).toContinuousLinearMap.adjoint v) = _
  rw [OrthogonalFamily.linearIsometry_apply,tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [hilbertInclusion_adjoint]
  rfl

end PolyCounterexample.GroupModel

namespace PolyCounterexample.HyperfiniteModel

open GroupModel Filter
open scoped Topology
local instance levelGroupDecEq : DecidableEq Group := Classical.decEq Group
local instance levelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _

/-- The finite set of group elements occurring at approximation level `n`. -/
def levelFinset (n : ℕ) : Finset Group := Finset.univ.map ⟨fun h : level n => (h : Group),Subtype.coe_injective⟩

/-- Membership in the level finset is membership in the corresponding subgroup. -/
theorem mem_levelFinset (n : ℕ) (g : Group) : g ∈ levelFinset n ↔ g ∈ level n := by
  simp only [levelFinset,Finset.mem_map,Finset.mem_univ,true_and,Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h,he⟩ => he ▸ h.property,fun hg => ⟨⟨g,hg⟩,rfl⟩⟩

/-- The level finsets exhaust the finitary permutation group. -/
theorem levelFinset_tendsto : Tendsto levelFinset atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro s
  obtain ⟨N,hN⟩ := finite_subset_level s
  refine ⟨N,?_⟩
  intro n hn g hg
  exact (mem_levelFinset n g).mpr (level_monotone hn (hN g hg))

/-- Orthogonal projection onto the coordinates supported at approximation level `n`. -/
def finiteProjection (n : ℕ) : GroupHilbert Group →L[ℂ] GroupHilbert Group :=
  coordinateProjection (fun h : level n => (h : Group)) Subtype.coe_injective

/-- Finite projection is the sum of the delta components supported at that level. -/
theorem finiteProjection_sum (n : ℕ) (v : GroupHilbert Group) :
    finiteProjection n v = ∑ g ∈ levelFinset n, lp.single (E := fun _ : Group => ℂ) 2 g (v g) := by
  classical
  rw [finiteProjection,coordinateProjection_finite]
  simp only [levelFinset,Finset.sum_map,Function.Embedding.coeFn_mk]

/-- Finite projections converge strongly to the identity. -/
theorem finiteProjection_strong (v : GroupHilbert Group) :
    Tendsto (fun n => finiteProjection n v) atTop (𝓝 v) := by
  have h := (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) v).comp levelFinset_tendsto
  simpa only [Function.comp_def,← finiteProjection_sum] using h

/-- Every finite projection is a contraction. -/
theorem finiteProjection_contraction (n : ℕ) : ‖finiteProjection n‖ ≤ 1 :=
  coordinateProjection_norm_le _ _

end PolyCounterexample.HyperfiniteModel
