module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteGroupCompression
public import PolyCounterexample.Proof.OperatorAlgebra.StrongWordLimits
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open Matrix
open scoped Matrix.Norms.L2Operator
variable {I G : Type*} [Fintype I]
local instance compressionWordsDecEqI : DecidableEq I := Classical.decEq I
local instance compressionWordsDecEqG : DecidableEq G := Classical.decEq G

/-- The Euclidean inclusion expands a vector in the selected delta coordinates. -/
theorem euclideanInclusion_sum (f : I → G) (hf : Function.Injective f) (v : EuclideanSpace ℂ I) :
    euclideanInclusion f hf v = ∑ i, lp.single (E := fun _ : G => ℂ) 2 (f i) (v i) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [PiLp.single_apply,Pi.single_apply]
  rw [hv,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,euclideanInclusion_single]
  simp only [← lp.single_smul,smul_eq_mul,mul_one]
  congr 1
  simpa only [← hv]

/-- Inclusion followed by adjoint restriction agrees with coordinate projection. -/
theorem euclideanInclusion_projection (f : I → G) (hf : Function.Injective f) (v : GroupHilbert G) :
    euclideanInclusion f hf ((euclideanInclusion f hf).toContinuousLinearMap.adjoint v) =
      coordinateProjection f hf v := by
  rw [euclideanInclusion_sum,coordinateProjection_finite]
  simp only [euclideanInclusion_adjoint]

/-- Evaluating an included vector at a selected coordinate recovers its original coordinate. -/
theorem euclideanInclusion_apply (f : I → G) (hf : Function.Injective f)
    (v : EuclideanSpace ℂ I) (i : I) : euclideanInclusion f hf v (f i) = v i := by
  have h := (euclideanInclusion f hf).inner_map_map (EuclideanSpace.single i 1) v
  rw [euclideanInclusion_single,lp.inner_single_left,EuclideanSpace.inner_single_left] at h
  simpa using h

/-- A compressed operator intertwines Euclidean inclusion with coordinate projection. -/
theorem compressionMatrix_intertwine (f : I → G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (v : EuclideanSpace ℂ I) :
    euclideanInclusion f hf ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)) (compressionMatrix f hf T) v) =
      coordinateProjection f hf (T (euclideanInclusion f hf v)) := by
  rw [compressionMatrix,(Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)).apply_symm_apply]
  exact euclideanInclusion_projection f hf _

/-- The compression intertwining identity extends to products indexed by words. -/
theorem compressionMatrix_word_intertwine {J : Type*} (f : I → G) (hf : Function.Injective f)
    (T : J → GroupHilbert G →L[ℂ] GroupHilbert G) (w : List J) (v : EuclideanSpace ℂ I) :
    euclideanInclusion f hf ((Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ))
      ((w.map (compressionMatrix f hf ∘ T)).prod) v) =
      ((w.map (fun j => coordinateProjection f hf*T j)).prod) (euclideanInclusion f hf v) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    simp only [List.map_cons,List.prod_cons,map_mul,Function.comp_apply]
    rw [ContinuousLinearMap.mul_apply,compressionMatrix_intertwine,ih]
    rfl

end PolyCounterexample.GroupModel

namespace PolyCounterexample.HyperfiniteModel

open GroupModel Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
local instance compressionLevelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _
local instance compressionLevelDecEq (n : ℕ) : DecidableEq (level n) := Classical.decEq _

/-- The matrix compression of an operator to approximation level `n`. -/
def levelMatrix (n : ℕ) (T : GroupHilbert Group →L[ℂ] GroupHilbert Group) :
    Matrix (level n) (level n) ℂ := compressionMatrix (level n).subtype Subtype.coe_injective T

/-- The normalized trace of a compressed word is the regular trace of its projected word. -/
theorem levelMatrix_word_trace {I : Type*} (n : ℕ)
    (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : ∀ i, T i ∈ groupVonNeumann Group) (w : List I) :
    (Fintype.card (level n) : ℂ)⁻¹*Matrix.trace ((w.map (levelMatrix n ∘ T)).prod) =
      regularTrace ((w.map (projectedTuple T n)).prod) := by
  have hinv : ∀ i, RightInvariantMatrix ((levelMatrix n ∘ T) i) :=
    fun i => compressionMatrix_rightInvariant (level n).subtype Subtype.coe_injective (T i) (hT i)
  rw [rightInvariantMatrix_trace (rightInvariantMatrix_word _ hinv w)]
  have hi := compressionMatrix_word_intertwine (level n).subtype Subtype.coe_injective
    T w (EuclideanSpace.single 1 1)
  erw [euclideanInclusion_single] at hi
  have he := congrArg (fun v : GroupHilbert Group => v 1) hi
  dsimp only at he
  change euclideanInclusion (level n).subtype Subtype.coe_injective
    ((Matrix.toEuclideanCLM (n := level n) (𝕜 := ℂ)) ((w.map (levelMatrix n ∘ T)).prod)
      (EuclideanSpace.single 1 1)) ((level n).subtype 1) =
      ((w.map (projectedTuple T n)).prod) (delta 1) 1 at he
  erw [euclideanInclusion_apply] at he
  rw [regularTrace_apply]
  convert he using 1
  change _ = (((w.map (levelMatrix n ∘ T)).prod)*ᵥ Pi.single 1 1) 1
  simp

/-- Normalized traces of compressed words converge to the regular trace of the original word. -/
theorem levelMatrix_word_tendsto {I : Type*}
    (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (hT : ∀ i, T i ∈ groupVonNeumann Group) (w : List I) :
    Tendsto (fun n => (Fintype.card (level n) : ℂ)⁻¹*
      Matrix.trace ((w.map (levelMatrix n ∘ T)).prod)) atTop
      (𝓝 (regularTrace ((w.map T).prod))) := by
  simp_rw [levelMatrix_word_trace _ T hT w,regularTrace_apply]
  exact (lp.evalCLM (E := fun _ : Group => ℂ) (p := 2) (𝕜 := ℂ) 1).continuous.continuousAt.tendsto.comp
    (projectedWord_strong T w (delta 1))

end PolyCounterexample.HyperfiniteModel
