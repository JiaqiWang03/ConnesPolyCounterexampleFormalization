module

public import PolyCounterexample.Proof.OperatorAlgebra.GroupVonNeumann
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]
local instance : DecidableEq G := Classical.decEq G

/-- The identity operator has canonical trace one. -/
@[simp] theorem regularTrace_one : regularTrace (1 : GroupHilbert G →L[ℂ] GroupHilbert G) = 1 := by
  rw [regularTrace_apply]
  change delta (1 : G) 1 = 1
  simp

/-- The trace of `star T * T` is the squared norm of the identity-vector image. -/
theorem regularTrace_square (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    (regularTrace (star T*T)).re = ‖T (delta 1)‖^2 := by
  change (inner ℂ (delta 1) ((star T) (T (delta 1)))).re = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (T (delta 1))

/-- The identity delta vector separates operators in the group von Neumann algebra. -/
theorem groupVonNeumann_separating {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (hz : T (delta 1) = 0) : T = 0 := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro g
  apply ContinuousLinearMap.ext
  intro c
  change T (lp.single 2 g c) = 0
  have he : lp.single 2 g c = c • delta g := by
    rw [delta,← lp.single_smul]
    simp
  rw [he,map_smul,groupVonNeumann_delta hT,hz,map_zero,smul_zero]

/-- The canonical trace is faithful on the group von Neumann algebra. -/
theorem groupVonNeumann_trace_faithful {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (hz : regularTrace (star T*T) = 0) : T = 0 := by
  apply groupVonNeumann_separating hT
  apply norm_eq_zero.mp
  have hn : ‖T (delta 1)‖^2 = 0 := by rw [← regularTrace_square,hz]; rfl
  exact sq_eq_zero_iff.mp hn

/-- Finiteness of the concrete von Neumann algebra: every isometry is unitary. -/
theorem groupVonNeumann_finite {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G) (hi : star T*T = 1) : T*star T = 1 := by
  let P := 1-T*star T
  have hstar : star T ∈ groupVonNeumann G := star_mem hT
  have hm : P ∈ groupVonNeumann G :=
    sub_mem (one_mem (groupVonNeumann G)) (mul_mem hT hstar)
  have hsa : star P = P := by
    change star (1-T*star T) = 1-T*star T
    rw [star_sub (1 : GroupHilbert G →L[ℂ] GroupHilbert G) (T*star T),star_one,star_mul,star_star]
  have hs : P*P = P := by
    have ht : (T*star T)*(T*star T) = T*star T := by
      calc
        _ = T*(star T*T)*star T := by simp only [mul_assoc]
        _ = T*star T := by rw [hi,mul_one]
    dsimp only [P]
    rw [sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,ht,sub_self,sub_zero]
  have ht : regularTrace P = 0 := by
    dsimp only [P]
    rw [map_sub,regularTrace_one,groupVonNeumann_trace_commute hT hstar,hi,regularTrace_one,sub_self]
  have hp : P = 0 := groupVonNeumann_trace_faithful hm (by rw [hsa,hs,ht])
  exact (sub_eq_zero.mp hp).symm

end PolyCounterexample.GroupModel
