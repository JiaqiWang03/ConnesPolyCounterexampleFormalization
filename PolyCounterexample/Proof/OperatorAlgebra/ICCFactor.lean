module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteTrace
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- Infinite conjugacy classes outside the identity. -/
def HasInfiniteConjugacyClasses (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → Set.Infinite {h : G | IsConj g h}

/-- Identity-vector coefficients of a central operator are invariant under conjugation. -/
theorem central_coefficient_conjugation {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G)
    (hc : ∀ S ∈ groupVonNeumann G, Commute T S) (g h : G) :
    T (delta 1) (h*g*h⁻¹) = T (delta 1) g := by
  have he := congrArg (fun S : GroupHilbert G →L[ℂ] GroupHilbert G => S (delta 1))
    (hc (leftRegular h) (leftRegular_mem h)).eq
  change T (leftRegular h (delta 1)) = leftRegular h (T (delta 1)) at he
  rw [leftRegular_delta,mul_one,groupVonNeumann_delta hT] at he
  have hv := congrArg (fun f : GroupHilbert G => f (h*g)) he
  simpa only [rightRegular_apply,inv_inv,leftRegular_apply,inv_mul_cancel_left] using hv

/-- Identity-vector coefficients of a central operator agree on conjugate group elements. -/
theorem central_coefficient_isConj {T : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hT : T ∈ groupVonNeumann G)
    (hc : ∀ S ∈ groupVonNeumann G, Commute T S) {g h : G} (hh : IsConj g h) :
    T (delta 1) h = T (delta 1) g := by
  obtain ⟨a,rfl⟩ := isConj_iff.mp hh
  exact central_coefficient_conjugation hT hc g a

/-- A central operator has zero coefficients on every nonidentity conjugacy class of an ICC group. -/
theorem icc_central_coefficient_zero (hG : HasInfiniteConjugacyClasses G)
    {T : GroupHilbert G →L[ℂ] GroupHilbert G} (hT : T ∈ groupVonNeumann G)
    (hc : ∀ S ∈ groupVonNeumann G, Commute T S) (g : G) (hg : g ≠ 1) : T (delta 1) g = 0 := by
  by_contra hn
  have hs : Summable (fun h : G => ‖T (delta 1) h‖^2) := by
    simpa using (lp.memℓp (T (delta 1))).summable (by norm_num)
  have ht := hs.subtype (fun h : G => IsConj g h)
  have he : Summable (fun _ : {h : G | IsConj g h} => ‖T (delta 1) g‖^2) :=
    ht.congr (fun h => by
      dsimp only [Function.comp_def]
      rw [central_coefficient_isConj hT hc h.property])
  have : Finite {h : G | IsConj g h} := Finite.of_summable_const (sq_pos_of_pos (norm_pos_iff.mpr hn)) he
  exact hG g hg (Set.toFinite _)

/-- The center of the group von Neumann algebra of an ICC group consists
exactly of scalar operators; no factor theorem is assumed. -/
theorem icc_center_scalar (hG : HasInfiniteConjugacyClasses G)
    {T : GroupHilbert G →L[ℂ] GroupHilbert G} (hT : T ∈ groupVonNeumann G)
    (hc : ∀ S ∈ groupVonNeumann G, Commute T S) : T = regularTrace T • 1 := by
  have hm : T-regularTrace T • 1 ∈ groupVonNeumann G :=
    sub_mem hT ((groupVonNeumann G).smul_mem (one_mem _) _)
  apply sub_eq_zero.mp
  apply groupVonNeumann_separating hm
  apply lp.ext
  funext g
  change T (delta 1) g-regularTrace T*delta (1:G) g = 0
  by_cases hg : g = 1
  · subst g
    simp only [delta_apply,ite_true,mul_one,regularTrace_apply,sub_self]
  · rw [icc_central_coefficient_zero hG hT hc g hg,delta_apply,if_neg (Ne.symm hg),mul_zero,sub_zero]

end PolyCounterexample.GroupModel
