module

public import PolyCounterexample.Proof.OperatorAlgebra.GroupVonNeumann
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {I G : Type*}
local instance hilbertInclusionDecEqI : DecidableEq I := Classical.decEq I
local instance hilbertInclusionDecEqG : DecidableEq G := Classical.decEq G

/-- A coordinate vector as a linear isometry of scalars into l2. -/
def coordinateIsometry (g : G) : ℂ →ₗᵢ[ℂ] GroupHilbert G where
  toFun z := lp.single (E := fun _ : G => ℂ) 2 g z
  map_add' x y := lp.single_add (E := fun _ : G => ℂ) 2 g x y
  map_smul' c z := lp.single_smul (E := fun _ : G => ℂ) (𝕜 := ℂ) 2 g c z
  norm_map' z := lp.norm_single (E := fun _ : G => ℂ) (by norm_num) g z

/-- Distinct coordinates selected by an injective map give orthogonal coordinate isometries. -/
theorem coordinate_orthogonal (f : I → G) (hf : Function.Injective f) :
    OrthogonalFamily ℂ (fun _ : I => ℂ) (fun i => coordinateIsometry (f i)) := by
  intro i j hij x y
  change inner ℂ (lp.single (E := fun _ : G => ℂ) 2 (f i) x) (lp.single (E := fun _ : G => ℂ) 2 (f j) y) = 0
  rw [lp.inner_single_left]
  simp [lp.single_apply,Pi.single_eq_of_ne (hf.ne hij)]

/-- Extension by zero along an injective map, as an actual Hilbert isometry. -/
def hilbertInclusion (f : I → G) (hf : Function.Injective f) : GroupHilbert I →ₗᵢ[ℂ] GroupHilbert G :=
  (coordinate_orthogonal f hf).linearIsometry

/-- The Hilbert inclusion sends coordinate vectors to the corresponding coordinate vectors. -/
theorem hilbertInclusion_single (f : I → G) (hf : Function.Injective f) (i : I) (z : ℂ) :
    hilbertInclusion f hf (lp.single 2 i z) = lp.single 2 (f i) z := by
  classical
  exact (coordinate_orthogonal f hf).linearIsometry_apply_single (i := i) z

/-- The adjoint of the Hilbert inclusion restricts a vector to the selected coordinates. -/
theorem hilbertInclusion_adjoint (f : I → G) (hf : Function.Injective f) (v : GroupHilbert G) (i : I) :
    (hilbertInclusion f hf).toContinuousLinearMap.adjoint v i = v (f i) := by
  classical
  have h := (hilbertInclusion f hf).toContinuousLinearMap.adjoint_inner_right (lp.single 2 i 1) v
  change inner ℂ (lp.single 2 i 1) ((hilbertInclusion f hf).toContinuousLinearMap.adjoint v) =
    inner ℂ (hilbertInclusion f hf (lp.single 2 i 1)) v at h
  rw [hilbertInclusion_single] at h
  rw [lp.inner_single_left,lp.inner_single_left] at h
  simpa using h

/-- Orthogonal projection onto the span of the coordinates selected by an injective map. -/
def coordinateProjection (f : I → G) (hf : Function.Injective f) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  (hilbertInclusion f hf).toContinuousLinearMap.comp (hilbertInclusion f hf).toContinuousLinearMap.adjoint

end PolyCounterexample.GroupModel
