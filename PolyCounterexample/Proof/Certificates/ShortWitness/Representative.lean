module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Support
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- Select the representative of the residual class with the given matrix, or the empty word. -/
def representativeRaw (m : RawMatrix) : RawWord :=
  match rawResidualClasses.find? (fun c ↦ c.matrix == m) with
  | some c => c.representative
  | none => []

/-- Select a certified word representative for a matrix in the image of the certificate map. -/
noncomputable def representative (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : CertificateWord :=
  (representativeRaw (matrixCode g)).toGroup

/-- The absolute-coefficient budget after removing each raw representative term. -/
def rawRepresentativeBudget : ℚ :=
  ((rawOriginalPolynomial.filter fun t ↦
    t.1 != representativeRaw (rawMatrixWord t.1)).map fun t ↦ |t.2|).sum

theorem rawResidual_matrices_nodup : (rawResidualClasses.map RawResidualClass.matrix).Nodup := by
  exact residualMatrixTable_nodup

theorem rawResidual_representativeRaw :
    rawResidualClasses.all (fun c ↦ c.terms.all fun t ↦
      decide (representativeRaw (rawMatrixWord t.word) = c.representative)) = true := by
  rw [List.all_eq_true]
  intro c hc
  rw [List.all_eq_true]
  intro t ht
  apply decide_eq_true
  have himage : rawMatrixWord t.word = c.matrix := by
    have h := rawResidual_images
    rw [List.all_eq_true] at h
    have hc' := h c hc
    simp only [RawResidualClass.imageCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc'
    exact hc'.1 t ht
  unfold representativeRaw
  cases hfind : rawResidualClasses.find? (fun d ↦ d.matrix == rawMatrixWord t.word) with
  | none =>
      have hn := List.find?_eq_none.mp hfind c hc
      exact False.elim (hn (by simp [himage]))
  | some d =>
      have hdmem := List.mem_of_find?_eq_some hfind
      have hdmatch := List.find?_some hfind
      have hmat : d.matrix = c.matrix := by
        have hd : d.matrix = rawMatrixWord t.word := by simpa using hdmatch
        rw [hd, himage]
      have hcNodup : rawResidualClasses.Nodup := List.Nodup.of_map _ rawResidual_matrices_nodup
      have hdc : d = c := (List.nodup_map_iff_inj_on hcNodup).mp
        rawResidual_matrices_nodup d hdmem c hc hmat
      simp [hdc]

theorem representativeRaw_of_mem {c : RawResidualClass} {t : RawResidualTerm}
    (hc : c ∈ rawResidualClasses) (ht : t ∈ c.terms) :
    representativeRaw (rawMatrixWord t.word) = c.representative := by
  have h := rawResidual_representativeRaw
  rw [List.all_eq_true] at h
  have hc' := h c hc
  rw [List.all_eq_true] at hc'
  simpa only [decide_eq_true_eq] using hc' t ht

theorem list_sum_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem rawResidual_representative_budget : rawRepresentativeBudget = rawResidualBudget := by
  have hclass (c : RawResidualClass) (hc : c ∈ rawResidualClasses) :
      (RawPoly.ofResidualClass c).filter
        (fun t ↦ t.1 != representativeRaw (rawMatrixWord t.1)) =
        (c.terms.filter fun t ↦ t.word != c.representative).map
          fun t ↦ (t.word, t.coefficient) := by
    rw [RawPoly.ofResidualClass, List.filter_map]
    congr 1
    apply List.filter_congr
    intro t ht
    simp only [Function.comp_apply]
    rw [representativeRaw_of_mem hc ht]
  rw [rawRepresentativeBudget, rawOriginalPolynomial, List.filter_flatMap, list_sum_flatMap,
    rawResidualBudget, residualListBudget]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [hclass c hc]
  simp [residualClassBudget, List.map_map, Function.comp_def]

theorem List.Nodup.eq_of_map {α β : Type*} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x l ih =>
      have hx := (List.nodup_cons.mp h).1
      have hl := (List.nodup_cons.mp h).2
      intro a ha b hb hab
      cases List.mem_cons.mp ha with
      | inl ha =>
          cases List.mem_cons.mp hb with
          | inl hb => rw [ha, hb]
          | inr hb =>
              subst a
              exact False.elim (hx (List.mem_map.mpr ⟨b, hb, hab.symm⟩))
      | inr ha =>
          cases List.mem_cons.mp hb with
          | inl hb =>
              subst b
              exact False.elim (hx (List.mem_map.mpr ⟨a, ha, hab⟩))
          | inr hb => exact ih hl a ha b hb hab

theorem rawResidual_image_of_mem {c : RawResidualClass} {t : RawResidualTerm}
    (hc : c ∈ rawResidualClasses) (ht : t ∈ c.terms) : rawMatrixWord t.word = c.matrix := by
  have h := rawResidual_images
  rw [List.all_eq_true] at h
  have hc' := h c hc
  simp only [RawResidualClass.imageCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc'
  exact hc'.1 t ht

theorem rawResidual_class_zero_sum {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    (c.terms.map fun t ↦ t.coefficient).sum = 0 := by
  have h := rawResidual_zero_sums
  rw [List.all_eq_true] at h
  simpa only [RawResidualClass.zeroSumCheck, beq_iff_eq] using h c hc

theorem rawResidual_class_path {c : RawResidualClass} {t : RawResidualTerm}
    (hc : c ∈ rawResidualClasses) (ht : t ∈ c.terms) :
    t.path.length ≤ 13 ∧
      c.pathSemantics t = c.representative.toGroup⁻¹ * t.word.toGroup := by
  have h := rawResidual_paths
  rw [List.all_eq_true] at h
  have hc' := h c hc
  simp only [RawResidualClass.pathCheck, List.all_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hc'
  exact hc' t ht

theorem rawResidual_representative_mem {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    ∃ t ∈ c.terms, t.word = c.representative := by
  have h := rawResidual_representatives
  rw [List.all_eq_true] at h
  have hc' := h c hc
  cases terms : c.terms with
  | nil => simp [RawResidualClass.representativeCheck, terms] at hc'
  | cons t ts =>
      refine ⟨t, by simp, ?_⟩
      have hcheck : t.word = c.representative ∧ t.path = [] := by
        simpa [RawResidualClass.representativeCheck, terms] using hc'
      exact hcheck.1

theorem rawOriginal_representativeRaw (t : RawWord × ℚ) (ht : t ∈ rawOriginalPolynomial) :
    ∃ c ∈ rawResidualClasses, ∃ s ∈ c.terms, s.word = t.1 ∧ s.coefficient = t.2 ∧
      representativeRaw (rawMatrixWord t.1) = c.representative := by
  rw [rawOriginalPolynomial, List.mem_flatMap] at ht
  obtain ⟨c, hc, ht⟩ := ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact ⟨c, hc, s, hs, rfl, rfl, representativeRaw_of_mem hc hs⟩

theorem rawResidual_coefficient (t : RawWord × ℚ) (ht : t ∈ rawOriginalPolynomial) :
    rawResidualRing.coeff t.1.toGroup = t.2 := by
  rw [rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize]
  exact RawPoly.eval_coeff rawOriginalPolynomial rawOriginalPolynomial_group_nodup t ht

theorem rawResidual_representative_image {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    rawMatrixWord c.representative = c.matrix := by
  have h := rawResidual_images
  rw [List.all_eq_true] at h
  have hc' := h c hc
  simp only [RawResidualClass.imageCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc'
  exact hc'.2

theorem rawOriginal_nodup : rawOriginalPolynomial.Nodup :=
  List.Nodup.of_map Prod.fst rawResidual_words_nodup

theorem rawOriginal_class_sublist {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    List.Sublist (RawPoly.ofResidualClass c) rawOriginalPolynomial := by
  change List.Sublist (RawPoly.ofResidualClass c)
    (rawResidualClasses.flatMap RawPoly.ofResidualClass)
  simpa using (List.singleton_sublist.mpr hc).flatMap RawPoly.ofResidualClass

theorem rawOriginal_class_nodup {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    (RawPoly.ofResidualClass c).Nodup :=
  rawOriginal_nodup.sublist (rawOriginal_class_sublist hc)

theorem rawOriginal_mem_of_class {c : RawResidualClass} (hc : c ∈ rawResidualClasses)
    {t : RawWord × ℚ} (ht : t ∈ RawPoly.ofResidualClass c) : t ∈ rawOriginalPolynomial :=
  (rawOriginal_class_sublist hc).subset ht

theorem rawResidual_representative_reduced {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    c.representative.reduce = c.representative := by
  obtain ⟨t, ht, hword⟩ := rawResidual_representative_mem hc
  have ht' : (t.word, t.coefficient) ∈ rawOriginalPolynomial :=
    rawOriginal_mem_of_class hc (List.mem_map.mpr ⟨t, ht, rfl⟩)
  simpa [hword] using (rawOriginalPolynomial_reduced (t.word, t.coefficient) ht').1

theorem rawResidual_representative_support {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    c.representative.toGroup ∈ rawResidualRing.coeff.support := by
  rw [rawResidual_support, List.mem_toFinset]
  obtain ⟨t, ht, hword⟩ := rawResidual_representative_mem hc
  exact List.mem_map.mpr ⟨(t.word, t.coefficient),
    rawOriginal_mem_of_class hc (List.mem_map.mpr ⟨t, ht, rfl⟩), by simp [hword]⟩

theorem rawOriginal_of_mem_support {u : CertificateWord}
    (hu : u ∈ rawResidualRing.coeff.support) :
    ∃ t ∈ rawOriginalPolynomial, t.1.toGroup = u := by
  rw [rawResidual_support, List.mem_toFinset] at hu
  exact List.mem_map.mp hu

theorem rawOriginal_filter_class_perm {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    (rawOriginalPolynomial.filter fun t ↦ decide
      (certificateImage t.1.toGroup = certificateImage c.representative.toGroup)).Perm
      (RawPoly.ofResidualClass c) := by
  apply List.Subperm.antisymm
  · apply (rawOriginal_nodup.filter _).subperm
    intro t ht
    obtain ⟨ht, himage⟩ := List.mem_filter.mp ht
    obtain ⟨d, hd, s, hs, hword, _hcoefficient, _hrepresentative⟩ :=
      rawOriginal_representativeRaw t ht
    have hmat : d.matrix = c.matrix := by
      calc
        d.matrix = rawMatrixWord s.word := (rawResidual_image_of_mem hd hs).symm
        _ = rawMatrixWord t.1 := congrArg rawMatrixWord hword
        _ = matrixCode (certificateImage t.1.toGroup) := rawMatrixWord_eq _
        _ = matrixCode (certificateImage c.representative.toGroup) :=
          congrArg matrixCode (of_decide_eq_true himage)
        _ = rawMatrixWord c.representative := (rawMatrixWord_eq _).symm
        _ = c.matrix := rawResidual_representative_image hc
    have hdc : d = c := List.Nodup.eq_of_map rawResidual_matrices_nodup d hd c hc hmat
    subst d
    exact List.mem_map.mpr ⟨s, hs, Prod.ext hword _hcoefficient⟩
  · apply (rawOriginal_class_nodup hc).subperm
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_filter]
    refine ⟨rawOriginal_mem_of_class hc (List.mem_map.mpr ⟨s, hs, rfl⟩), ?_⟩
    apply decide_eq_true
    apply matrixCode_injective
    rw [← rawMatrixWord_eq, ← rawMatrixWord_eq, rawResidual_image_of_mem hc hs,
      rawResidual_representative_image hc]

/-- The residual coefficients over each matrix-equivalence class sum to zero. -/
theorem rawResidual_class_sum {c : RawResidualClass} (hc : c ∈ rawResidualClasses) :
    ∑ u ∈ rawResidualRing.coeff.support.filter
      (fun u ↦ certificateImage u = certificateImage c.representative.toGroup),
      rawResidualRing.coeff u = 0 := by
  rw [rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize]
  calc
    _ = ((rawOriginalPolynomial.filter fun t ↦
        certificateImage t.1.toGroup = certificateImage c.representative.toGroup).map
        fun t ↦ rawOriginalPolynomial.eval.coeff t.1.toGroup).sum :=
      RawPoly.sum_support_filter rawOriginalPolynomial rawOriginalPolynomial_group_nodup
        (fun t ht ↦ (rawOriginalPolynomial_reduced t ht).2) _ _
    _ = ((rawOriginalPolynomial.filter fun t ↦
        certificateImage t.1.toGroup = certificateImage c.representative.toGroup).map
        Prod.snd).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      exact RawPoly.eval_coeff rawOriginalPolynomial rawOriginalPolynomial_group_nodup t
        (List.mem_filter.mp ht).1
    _ = ((RawPoly.ofResidualClass c).map Prod.snd).sum :=
      ((rawOriginal_filter_class_perm hc).map Prod.snd).sum_eq
    _ = 0 := by
      simpa [RawPoly.ofResidualClass, Function.comp_def] using rawResidual_class_zero_sum hc

/-- The nonrepresentative support budget equals the required short-certificate bound. -/
theorem rawResidual_budget_sum :
    ∑ u ∈ rawResidualRing.coeff.support.filter
      (fun u ↦ u ≠ representative (certificateImage u)), |rawResidualRing.coeff u| =
      shortCertificateBudget := by
  have hpred (t : RawWord × ℚ) (ht : t ∈ rawOriginalPolynomial) :
      decide (t.1.toGroup ≠ representative (certificateImage t.1.toGroup)) =
        (t.1 != representativeRaw (rawMatrixWord t.1)) := by
    obtain ⟨c, hc, s, hs, _hword, _hcoefficient, hrep⟩ := rawOriginal_representativeRaw t ht
    have hrepReduced : (representativeRaw (rawMatrixWord t.1)).reduce =
        representativeRaw (rawMatrixWord t.1) := by
      rw [hrep]
      exact rawResidual_representative_reduced hc
    have hrepresentative : representative (certificateImage t.1.toGroup) =
        (representativeRaw (rawMatrixWord t.1)).toGroup := by
      simp [representative, ← rawMatrixWord_eq]
    rw [hrepresentative]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, bne_iff_ne]
    apply not_congr
    constructor
    · intro hg
      exact RawWord.toGroup_injective_on_reduced _ _
        (rawOriginalPolynomial_reduced t ht).1 hrepReduced hg
    · intro hraw
      exact congrArg RawWord.toGroup hraw
  rw [rawResidualRing, rawResidualPolynomial, RawPoly.eval_normalize]
  calc
    _ = ((rawOriginalPolynomial.filter fun t ↦
        t.1.toGroup ≠ representative (certificateImage t.1.toGroup)).map
        fun t ↦ |rawOriginalPolynomial.eval.coeff t.1.toGroup|).sum :=
      RawPoly.sum_support_filter rawOriginalPolynomial rawOriginalPolynomial_group_nodup
        (fun t ht ↦ (rawOriginalPolynomial_reduced t ht).2) _ _
    _ = ((rawOriginalPolynomial.filter fun t ↦
        t.1.toGroup ≠ representative (certificateImage t.1.toGroup)).map
        fun t ↦ |t.2|).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      exact congrArg abs (RawPoly.eval_coeff rawOriginalPolynomial
        rawOriginalPolynomial_group_nodup t (List.mem_filter.mp ht).1)
    _ = ((rawOriginalPolynomial.filter fun t ↦
        t.1 != representativeRaw (rawMatrixWord t.1)).map fun t ↦ |t.2|).sum := by
      rw [List.filter_congr hpred]
    _ = rawRepresentativeBudget := rfl
    _ = rawResidualBudget := rawResidual_representative_budget
    _ = shortCertificateBudget := rawResidual_budget

end PolyCounterexample.Blueprint.ShortWitness
