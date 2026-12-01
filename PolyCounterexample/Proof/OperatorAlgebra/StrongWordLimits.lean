module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteProjections
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open Filter
open scoped Topology

/-- Strong convergence may be applied to moving vectors when operator norms
are uniformly bounded. -/
theorem strong_apply_moving {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H) (C : ℝ)
    (hbound : ∀ n, ‖T n‖ ≤ C) (hstrong : ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (S v)))
    (v : ℕ → H) (v₀ : H) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => T n (v n)) atTop (𝓝 (S v₀)) := by
  have hzero : Tendsto (fun n => T n (v n-v₀)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (fun n => ((T n).le_opNorm (v n-v₀)).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)))
    simpa using (hv.sub_const v₀).norm.const_mul C
  have h := hzero.add (hstrong v₀)
  simpa only [map_sub,sub_add_cancel,zero_add] using h

end PolyCounterexample

namespace PolyCounterexample.HyperfiniteModel

open GroupModel Filter
open scoped Topology

/-- Left-compress a family of operators by the finite projection at level `n`. -/
def projectedTuple {I : Type*} (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (n : ℕ) (i : I) : GroupHilbert Group →L[ℂ] GroupHilbert Group := finiteProjection n*T i

/-- Projection does not increase the norm of any member of an operator family. -/
theorem projectedTuple_bound {I : Type*} (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (n : ℕ) (i : I) : ‖projectedTuple T n i‖ ≤ ‖T i‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (finiteProjection_contraction n)
    (norm_nonneg _)).trans_eq (one_mul _))

/-- Each projected operator converges strongly to its unprojected counterpart. -/
theorem projectedTuple_strong {I : Type*} (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (i : I) (v : GroupHilbert Group) :
    Tendsto (fun n => projectedTuple T n i v) atTop (𝓝 (T i v)) := finiteProjection_strong (T i v)

/-- Products of projected operators converge strongly to the corresponding original product. -/
theorem projectedWord_strong {I : Type*} (T : I → GroupHilbert Group →L[ℂ] GroupHilbert Group)
    (w : List I) (v : GroupHilbert Group) :
    Tendsto (fun n => ((w.map (projectedTuple T n)).prod) v) atTop (𝓝 ((w.map T).prod v)) := by
  induction w with
  | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v))
  | cons i w ih =>
    exact strong_apply_moving (fun n => projectedTuple T n i) (T i) ‖T i‖
      (fun n => projectedTuple_bound T n i) (projectedTuple_strong T i)
      (fun n => ((w.map (projectedTuple T n)).prod) v) ((w.map T).prod v) ih

end PolyCounterexample.HyperfiniteModel
