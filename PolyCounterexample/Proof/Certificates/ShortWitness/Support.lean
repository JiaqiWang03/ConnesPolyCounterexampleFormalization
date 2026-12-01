module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualSemantics
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

theorem RawPoly.coeff_eval (p : RawPoly) :
    p.eval.coeff = (p.map fun (w, c) ↦ Finsupp.single w.toGroup c).sum := by
  induction p with
  | nil => rfl
  | cons head p ih =>
      rcases head with ⟨w, c⟩
      simp only [List.map_cons, List.sum_cons]
      change (MonoidAlgebra.single w.toGroup c + RawPoly.eval p).coeff = _
      rw [MonoidAlgebra.coeff_add, ih, MonoidAlgebra.coeff_single]

theorem RawPoly.fold_support (p : RawPoly) (hc : ∀ t ∈ p, t.2 ≠ 0) :
    (p.map fun (w, c) ↦ Finsupp.single w.toGroup c).foldr
      (Finsupp.support · ⊔ ·) ∅ = (p.map fun t ↦ t.1.toGroup).toFinset := by
  induction p with
  | nil => rfl
  | cons head p ih =>
      rcases head with ⟨w, c⟩
      simp only [List.map_cons, List.foldr_cons, List.toFinset_cons]
      rw [Finsupp.support_single _ (hc (w, c) (by simp)), Finset.sup_eq_union]
      · rw [ih (fun t ht ↦ hc t (by simp [ht]))]
        rfl

/-- Distinct nonzero terms give exactly the support of the evaluated raw polynomial. -/
theorem RawPoly.support_eval (p : RawPoly)
    (hne : (p.map fun t ↦ t.1.toGroup).Nodup) (hc : ∀ t ∈ p, t.2 ≠ 0) :
    p.eval.coeff.support = (p.map fun t ↦ t.1.toGroup).toFinset := by
  rw [RawPoly.coeff_eval, List.support_sum_eq]
  · exact RawPoly.fold_support p hc
  · rw [List.pairwise_map]
    have hp : p.Pairwise (fun a b ↦ a.1.toGroup ≠ b.1.toGroup) := by
      rw [← List.pairwise_map]
      exact List.nodup_iff_pairwise_ne.mp hne
    apply hp.imp_of_mem
    intro a b ha hb hab
    simp [Function.onFun, Finsupp.support_single _ (hc a ha),
      Finsupp.support_single _ (hc b hb), hab]

theorem RawPoly.eval_coeff_eq_zero (p : RawPoly) (u : CertificateWord)
    (hu : u ∉ p.map fun t ↦ t.1.toGroup) : p.eval.coeff u = 0 := by
  by_contra hz
  rw [RawPoly.coeff_eval] at hz
  have hs := List.support_sum_subset (p.map fun (w, c) ↦
    Finsupp.single w.toGroup c) (Finsupp.mem_support_iff.mpr hz)
  rw [List.mem_foldr_sup_support_iff] at hs
  obtain ⟨f, hf, hu'⟩ := hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
  rcases a with ⟨w, c⟩
  rw [Finsupp.mem_support_single] at hu'
  apply hu
  rw [hu'.1]
  exact List.mem_map.mpr ⟨(w, c), ha, rfl⟩

theorem RawPoly.eval_coeff (p : RawPoly) (hne : (p.map fun t ↦ t.1.toGroup).Nodup)
    (t : RawWord × ℚ) (ht : t ∈ p) : p.eval.coeff t.1.toGroup = t.2 := by
  induction p with
  | nil => cases ht
  | cons a p ih =>
      have hn := List.nodup_cons.mp hne
      cases List.mem_cons.mp ht with
      | inl hta =>
          subst a
          simp only [RawPoly.coeff_eval, List.map_cons, List.sum_cons, Finsupp.add_apply,
            Finsupp.single_apply, ite_true]
          rw [← RawPoly.coeff_eval, RawPoly.eval_coeff_eq_zero p t.1.toGroup hn.1, add_zero]
      | inr ht =>
          simp only [RawPoly.coeff_eval, List.map_cons, List.sum_cons, Finsupp.add_apply]
          rw [← RawPoly.coeff_eval]
          have hne' : a.1.toGroup ≠ t.1.toGroup := by
            intro h
            exact hn.1 (List.mem_map.mpr ⟨t, ht, h.symm⟩)
          simp [hne', ih hn.2 ht]

theorem sum_map_toFinset {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (l : List α) (w : α → β) (hne : (l.map w).Nodup) (f : β → M) :
    ∑ u ∈ (l.map w).toFinset, f u = (l.map fun t ↦ f (w t)).sum := by
  simpa only [List.map_map, Function.comp_def] using List.sum_toFinset f hne

theorem sum_map_toFinset_filter {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (l : List α) (w : α → β) (hne : (l.map w).Nodup) (P : β → Prop) [DecidablePred P]
    (f : β → M) :
    ∑ u ∈ (l.map w).toFinset.filter P, f u =
      ((l.filter fun t ↦ P (w t)).map fun t ↦ f (w t)).sum := by
  have hlist : (l.map w).filter (fun u ↦ decide (P u)) =
      (l.filter fun t ↦ decide (P (w t))).map w := by
    rw [List.filter_map]
    rfl
  calc
    _ = ∑ u ∈ ((l.map w).filter fun u ↦ decide (P u)).toFinset, f u := by
      congr 1
      ext u
      simp
    _ = (((l.map w).filter fun u ↦ decide (P u)).map f).sum :=
      List.sum_toFinset f (hne.filter _)
    _ = _ := by rw [hlist]; simp [List.map_map, Function.comp_def]

theorem RawPoly.sum_support (p : RawPoly)
    (hne : (p.map fun t ↦ t.1.toGroup).Nodup) (hc : ∀ t ∈ p, t.2 ≠ 0)
    (f : CertificateWord → ℚ) :
    ∑ u ∈ p.eval.coeff.support, f u = (p.map fun t ↦ f t.1.toGroup).sum := by
  rw [RawPoly.support_eval p hne hc]
  exact sum_map_toFinset p (fun t ↦ t.1.toGroup) hne f

/-- A filtered support sum can be computed directly from the corresponding raw terms. -/
theorem RawPoly.sum_support_filter (p : RawPoly)
    (hne : (p.map fun t ↦ t.1.toGroup).Nodup) (hc : ∀ t ∈ p, t.2 ≠ 0)
    (P : CertificateWord → Prop) [DecidablePred P] (f : CertificateWord → ℚ) :
    ∑ u ∈ p.eval.coeff.support.filter P, f u =
      ((p.filter fun t ↦ P t.1.toGroup).map fun t ↦ f t.1.toGroup).sum := by
  rw [RawPoly.support_eval p hne hc]
  exact sum_map_toFinset_filter p (fun t ↦ t.1.toGroup) hne P f

theorem RawWord.toGroup_injective_on_reduced (u v : RawWord)
    (hu : u.reduce = u) (hv : v.reduce = v) (h : u.toGroup = v.toGroup) : u = v := by
  rw [← hu, ← hv]
  exact congrArg (List.map RawWord.ofLetter) (FreeGroup.reduce.sound h)

theorem rawOriginalPolynomial_reduced (t : RawWord × ℚ) (ht : t ∈ rawOriginalPolynomial) :
    t.1.reduce = t.1 ∧ t.2 ≠ 0 := by
  have h := rawResidual_reduced
  rw [List.all_eq_true] at h
  rw [rawOriginalPolynomial, List.mem_flatMap] at ht
  obtain ⟨c, hc, ht⟩ := ht
  have hc' := h c hc
  rw [List.all_eq_true] at hc'
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc' s hs

theorem rawOriginalPolynomial_group_nodup :
    (rawOriginalPolynomial.map fun t ↦ t.1.toGroup).Nodup := by
  have hmap : (rawOriginalPolynomial.map fun t ↦ t.1.toGroup) =
      rawResidualWords.map RawWord.toGroup := by
    simp [rawResidualWords, List.map_map, Function.comp_def]
  rw [hmap]
  apply List.Nodup.map_on _ rawResidual_words_nodup
  intro u hu v hv huv
  obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
  obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
  exact RawWord.toGroup_injective_on_reduced _ _
    (rawOriginalPolynomial_reduced u' hu').1 (rawOriginalPolynomial_reduced v' hv').1 huv

/-- The residual support is exactly the set of group words in the raw residual data. -/
theorem rawResidual_support : rawResidualRing.coeff.support =
    (rawOriginalPolynomial.map fun t ↦ t.1.toGroup).toFinset := by
  rw [rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize]
  exact RawPoly.support_eval rawOriginalPolynomial rawOriginalPolynomial_group_nodup
    (fun t ht ↦ (rawOriginalPolynomial_reduced t ht).2)

end PolyCounterexample.Blueprint.ShortWitness
