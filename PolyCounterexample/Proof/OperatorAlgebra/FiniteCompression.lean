module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteProjections
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I G : Type*} [Fintype I]
local instance finiteCompressionDecEqI : DecidableEq I := Classical.decEq I
local instance finiteCompressionDecEqG : DecidableEq G := Classical.decEq G

/-- The isometric inclusion of a finite Euclidean coordinate space into the group Hilbert space. -/
def euclideanInclusion (f : I → G) (hf : Function.Injective f) :
    EuclideanSpace ℂ I →ₗᵢ[ℂ] GroupHilbert G :=
  (hilbertInclusion f hf).comp (lpPiLpₗᵢ (p := 2) (fun _ : I => ℂ) ℂ).symm.toLinearIsometry

/-- The Euclidean inclusion sends a standard basis vector to the selected group coordinate. -/
theorem euclideanInclusion_single (f : I → G) (hf : Function.Injective f) (i : I) :
    euclideanInclusion f hf (EuclideanSpace.single i 1) = lp.single (E := fun _ : G => ℂ) 2 (f i) 1 := by
  change hilbertInclusion f hf (lp.single 2 i 1) = _
  exact hilbertInclusion_single f hf i 1

/-- The adjoint of the Euclidean inclusion reads off the selected coordinates. -/
theorem euclideanInclusion_adjoint (f : I → G) (hf : Function.Injective f) (v : GroupHilbert G) (i : I) :
    (euclideanInclusion f hf).toContinuousLinearMap.adjoint v i = v (f i) := by
  have h := (euclideanInclusion f hf).toContinuousLinearMap.adjoint_inner_right (EuclideanSpace.single i 1) v
  change inner ℂ (EuclideanSpace.single i 1) ((euclideanInclusion f hf).toContinuousLinearMap.adjoint v) =
    inner ℂ (euclideanInclusion f hf (EuclideanSpace.single i 1)) v at h
  rw [euclideanInclusion_single,EuclideanSpace.inner_single_left,lp.inner_single_left] at h
  simpa using h

/-- Compression of an operator to the finite Euclidean subspace. -/
def compressionOperator (f : I → G) (hf : Function.Injective f) (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I :=
  (euclideanInclusion f hf).toContinuousLinearMap.adjoint.comp
    (T.comp (euclideanInclusion f hf).toContinuousLinearMap)

/-- The matrix of a compressed operator in the standard Euclidean basis. -/
def compressionMatrix (f : I → G) (hf : Function.Injective f) (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    Matrix I I ℂ := (Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).symm (compressionOperator f hf T)

/-- Entries of the compression matrix are matrix coefficients of the original operator. -/
theorem compressionMatrix_entry (f : I → G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (i j : I) :
    compressionMatrix f hf T i j = T (lp.single (E := fun _ : G => ℂ) 2 (f j) 1) (f i) := by
  have hm : ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (compressionMatrix f hf T) (EuclideanSpace.single j 1)) i =
      compressionMatrix f hf T i j := by
    change ((compressionMatrix f hf T)*ᵥ Pi.single j 1) i = _
    simp [Matrix.mulVec_single_one]
  rw [← hm,compressionMatrix,(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).apply_symm_apply]
  change ((euclideanInclusion f hf).toContinuousLinearMap.adjoint
    (T (euclideanInclusion f hf (EuclideanSpace.single j 1)))) i = _
  rw [euclideanInclusion_adjoint,euclideanInclusion_single]

/-- Matrix compression commutes with taking adjoints. -/
theorem compressionMatrix_star (f : I → G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    compressionMatrix f hf (star T) = star (compressionMatrix f hf T) := by
  rw [compressionMatrix,compressionMatrix,← map_star]
  congr 1
  change _ = (compressionOperator f hf T).adjoint
  simp only [compressionOperator,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.comp_assoc]

/-- The Euclidean inclusion has operator norm at most one. -/
theorem euclideanInclusion_norm_le (f : I → G) (hf : Function.Injective f) :
    ‖(euclideanInclusion f hf).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  change ‖euclideanInclusion f hf v‖ ≤ 1*‖v‖
  rw [(euclideanInclusion f hf).norm_map,one_mul]

/-- Compression does not increase the operator norm. -/
theorem compressionMatrix_norm_le (f : I → G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : ‖compressionMatrix f hf T‖ ≤ ‖T‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,compressionMatrix,(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).apply_symm_apply]
  let V := (euclideanInclusion f hf).toContinuousLinearMap
  have hV : ‖V‖ ≤ 1 := euclideanInclusion_norm_le f hf
  change ‖V.adjoint.comp (T.comp V)‖ ≤ ‖T‖
  calc
    _ ≤ ‖V.adjoint‖*‖T.comp V‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖V‖*(‖T‖*‖V‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      gcongr
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1*(‖T‖*1) := by gcongr
    _ = _ := by ring

end PolyCounterexample.GroupModel
