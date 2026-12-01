module

public import PolyCounterexample.Proof.Certificates.ShortWitness.StreamingMerge
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness.RawPoly

private abbrev KeyLT (a b : RawWord × ℚ) := a.1 < b.1

private def coeff (w : RawWord) (p : RawPoly) : ℚ :=
  (p.map fun t ↦ if t.1 = w then t.2 else 0).sum

private theorem after_insert {u v : RawWord} {c : ℚ} {p : RawPoly}
    (hw : u < v) (hp : ∀ t ∈ p, u < t.1) : ∀ t ∈ insert v c p, u < t.1 := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insert, h, hw]
  | cons b p ih =>
    obtain ⟨x, y⟩ := b
    have hx := hp _ (.head _)
    have ht : ∀ t ∈ p, u < t.1 := fun t h ↦ hp t (.tail _ h)
    have hi := ih ht
    simp only [insert]
    split_ifs <;> simp_all <;> assumption

private theorem sorted_insert (v : RawWord) (c : ℚ) (p : RawPoly) (hp : p.Pairwise KeyLT) :
    (insert v c p).Pairwise KeyLT := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insert, h]
  | cons b p ih =>
    obtain ⟨w, d⟩ := b
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp hp
    simp only [insert]
    split_ifs with h eq hlt hz
    · exact tail
    · subst v
      exact List.pairwise_cons.mpr ⟨head, tail⟩
    · exact hp
    · apply List.pairwise_cons.mpr
      exact ⟨by simpa [KeyLT, hlt] using
                  (show ∀ t ∈ p, v < t.1 from fun t ht ↦ lt_trans hlt (head t ht)), hp⟩
    · exact List.pairwise_cons.mpr ⟨after_insert (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)) head,
        ih tail⟩

private theorem nz_insert (v : RawWord) (c : ℚ) (p : RawPoly) (hp : ∀ t ∈ p, t.2 ≠ 0) :
    ∀ t ∈ insert v c p, t.2 ≠ 0 := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insert, h]
  | cons b p ih =>
    obtain ⟨w,d⟩ := b
    have hd := hp _ (.head _)
    have ht : ∀ t ∈ p, t.2 ≠ 0 := fun t h ↦ hp t (.tail _ h)
    have hi := ih ht
    simp only [insert]
    split_ifs <;> simp_all <;> assumption

private theorem normal_spec (p : RawPoly) :
    p.normalize.Pairwise KeyLT ∧ ∀ t ∈ p.normalize, t.2 ≠ 0 := by
  induction p with
  | nil => simp [normalize]
  | cons a p ih => exact ⟨sorted_insert _ _ _ ih.1, nz_insert _ _ _ ih.2⟩

private theorem coeff_insert (x w : RawWord) (c : ℚ) (p : RawPoly) :
    coeff x (insert w c p) = (if w = x then c else 0) + coeff x p := by
  induction p with
  | nil => by_cases h : c = 0 <;> simp [insert, coeff, h]
  | cons b p ih =>
    obtain ⟨v, d⟩ := b
    simp only [insert]
    split_ifs <;> simp_all [coeff, List.map_cons, List.sum_cons] <;> (try split_ifs at *) <;> grind

private theorem coeff_normalize (x : RawWord) (p : RawPoly) : coeff x p.normalize = coeff x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨w,c⟩ := a
    rw [normalize, coeff_insert, ih]
    rfl

private theorem coeff_below {x : RawWord} {p : RawPoly} (h : ∀ t ∈ p, x < t.1) :
    coeff x p = 0 := by
  apply List.sum_eq_zero
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro t ht
  simp [ne_of_gt (h t ht)]

private theorem canonical_ext (p q : RawPoly) (sp : p.Pairwise KeyLT) (sq : q.Pairwise KeyLT)
    (np : ∀ t ∈ p, t.2 ≠ 0) (nq : ∀ t ∈ q, t.2 ≠ 0)
    (h : ∀ w, coeff w p = coeff w q) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons b q =>
      have hb := h b.1
      have hq := coeff_below (List.pairwise_cons.mp sq).1
      simp [coeff] at hb hq
      exact False.elim (nq b (.head _) (by grind))
  | cons a p ih =>
    have ap := List.pairwise_cons.mp sp
    have ha := coeff_below ap.1
    cases q with
    | nil =>
      have hb := h a.1
      simp [coeff] at hb ha
      exact False.elim (np a (.head _) (by grind))
    | cons b q =>
      have bq := List.pairwise_cons.mp sq
      have hb := coeff_below bq.1
      have heads : a.1 = b.1 := by
        rcases lt_trichotomy a.1 b.1 with hl | he | hr
        · have hz := coeff_below (p := b :: q) (x := a.1)
              (by simpa [hl] using (show ∀ t ∈ q, a.1 < t.1 from fun t ht ↦ lt_trans hl (bq.1 t ht)))
          have hv := h a.1
          simp [coeff] at hv ha hz
          exact False.elim (np a (.head _) (by grind))
        · exact he
        · have hz := coeff_below (p := a :: p) (x := b.1)
              (by simpa [hr] using (show ∀ t ∈ p, b.1 < t.1 from fun t ht ↦ lt_trans hr (ap.1 t ht)))
          have hv := h b.1
          simp [coeff] at hv hb hz
          exact False.elim (nq b (.head _) (by grind))
      have ab : a = b := by
        apply Prod.ext heads
        have hv := h a.1
        simp [coeff, ← heads] at hv ha hb
        grind
      subst b
      congr 1
      apply ih _ ap.2 bq.2 (fun t ht ↦ np t (.tail _ ht)) (fun t ht ↦ nq t (.tail _ ht))
      intro w
      simpa [coeff] using h w

/-- Sorting the inputs first preserves every coefficient and the exact normalized list. -/
theorem normalize_perm {p q : RawPoly} (h : p.Perm q) : p.normalize = q.normalize := by
  apply canonical_ext _ _ (normal_spec p).1 (normal_spec q).1 (normal_spec p).2 (normal_spec q).2
  intro w
  simp only [coeff_normalize]
  exact (h.map _).sum_eq

private def above (x : RawWord) (p : RawPoly) := ∀ t ∈ p, x < t.1

private theorem above_cons (x : RawWord) (a : RawWord × ℚ) (p : RawPoly) :
    above x (a :: p) ↔ x < a.1 ∧ above x p := by simp [above]

private theorem above_merge (x : RawWord) (p q : RawPoly) :
    above x p → above x q → above x (merge p q) := by
  induction p, q using merge.induct <;>
    simp_all [merge, above_cons] <;> grind [above_cons]

private def valid (p : RawPoly) := p.Pairwise KeyLT ∧ ∀ t ∈ p, t.2 ≠ 0

private theorem valid_cons (a : RawWord × ℚ) (p : RawPoly) :
    valid (a :: p) ↔ above a.1 p ∧ a.2 ≠ 0 ∧ valid p := by
  simp [valid, above, KeyLT, List.pairwise_cons, and_assoc, and_left_comm]

private theorem valid_merge (p q : RawPoly) : valid p → valid q → valid (merge p q) := by
  induction p, q using merge.induct with
  | case1 q => simp [merge]
  | case2 p h => cases p <;> simp_all [merge]
  | case3 c p v d q h ih => simp_all [merge, valid_cons]
  | case4 c p v d q h ih =>
    simp only [merge, ite_true, if_neg h, valid_cons, Prod.fst, Prod.snd]
    rintro ⟨hp, _, vp⟩ ⟨hq, _, vq⟩
    exact ⟨above_merge _ _ _ hp hq, h, ih vp vq⟩
  | case5 u c p v d q h lt ih =>
    intro hp hq
    obtain ⟨ap, nz, vp⟩ := (valid_cons _ _).mp hp
    rw [merge, if_neg h, if_pos lt, valid_cons]
    have aq : above u ((v,d)::q) := (above_cons _ _ _).mpr
      ⟨lt, fun t ht ↦ lt_trans lt (((valid_cons _ _).mp hq).1 t ht)⟩
    exact ⟨above_merge _ _ _ ap aq, nz, ih vp hq⟩
  | case6 u c p v d q h lt ih =>
    intro hp hq
    obtain ⟨aq, nz, vq⟩ := (valid_cons _ _).mp hq
    rw [merge, if_neg h, if_neg lt, valid_cons]
    have vu := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm h)
    have ap : above v ((u,c)::p) := (above_cons _ _ _).mpr
      ⟨vu, fun t ht ↦ lt_trans vu (((valid_cons _ _).mp hp).1 t ht)⟩
    exact ⟨above_merge _ _ _ ap aq, nz, ih hp vq⟩

private theorem coeff_cons (x : RawWord) (a : RawWord × ℚ) (p : RawPoly) :
    coeff x (a :: p) = (if a.1 = x then a.2 else 0) + coeff x p := rfl

private theorem coeff_merge (x : RawWord) (p q : RawPoly) :
    coeff x (merge p q) = coeff x p + coeff x q := by
  induction p, q using merge.induct with
  | case1 q => simp [merge, coeff]
  | case2 p h => cases p <;> simp_all [merge, coeff]
  | case3 c p v d q h ih | case4 c p v d q h ih =>
    simp only [merge, ite_true, h, if_false, coeff_cons, Prod.fst, Prod.snd, ih]
    split_ifs <;> grind
  | case5 u c p v d q h lt ih | case6 u c p v d q h lt ih =>
    simp only [merge, if_neg h, lt, ite_true, ite_false, coeff_cons] at *
    rw [ih]
    abel

/-- Normalize independent blocks and merge their sorted tables exactly. -/
theorem normalize_append_stream (p q : RawPoly) :
    normalize (p ++ q) = streamMerge p.normalize q.normalize := by
  rw [← fastMerge_eq_streamMerge, fastMerge, fuelMerge_eq _ _ _ le_rfl]
  have v := valid_merge _ _ (normal_spec p) (normal_spec q)
  apply canonical_ext _ _ (normal_spec _).1 v.1 (normal_spec _).2 v.2
  intro x
  rw [coeff_normalize, coeff_merge, coeff_normalize, coeff_normalize]
  simp [coeff]

/-- Sum normalized blocks, splitting the original indices before evaluating the terms. -/
def blockSum {α : Type} (f : α → RawPoly) : ℕ → List α → RawPoly
  | 0, xs => xs.foldr (fun x p ↦ streamMerge (f x) p) []
  | _ + 1, [] => []
  | _ + 1, [a] => f a
  | n + 1, a :: b :: xs =>
    let l := a :: b :: xs
    streamMerge (blockSum f n (l.take (l.length / 2))) (blockSum f n (l.drop (l.length / 2)))

private theorem blockSum_spec {α : Type} (f g : α → RawPoly) (h : ∀ x, f x = normalize (g x))
    (n : ℕ) (xs : List α) : blockSum f n xs = normalize (xs.flatMap g) := by
  induction n generalizing xs with
  | zero =>
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change streamMerge (f a) (blockSum f 0 xs) = _
      rw [ih, h, List.flatMap_cons, normalize_append_stream]
  | succ n ih =>
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
    · rfl
    · simpa [blockSum] using h a
    · let l := a :: b :: xs
      let k := l.length / 2
      change streamMerge (blockSum f n (l.take k)) (blockSum f n (l.drop k)) = _
      rw [ih, ih, ← normalize_append_stream, ← List.flatMap_append, List.take_append_drop]

def productTerm (a b : RawWord × ℚ) : RawWord × ℚ := ((a.1 ++ b.1).reduce, a.2 * b.2)

/-- Normalize each row by balanced merging, and then merge the rows. -/
def blockProduct (p q : RawPoly) : RawPoly :=
  blockSum (fun a ↦ blockSum (fun b ↦ normalize [productTerm a b]) 8 q) 8 p

theorem blockProduct_eq (p q : RawPoly) : blockProduct p q = normalize (product p q) := by
  unfold blockProduct product
  apply blockSum_spec
  intro a
  simpa only [← List.map_eq_flatMap, productTerm] using
    blockSum_spec (fun b ↦ normalize [productTerm a b]) (fun b ↦ [productTerm a b])
      (fun _ ↦ rfl) 8 q

/-- Evaluate a weighted square without insertion-sorting its entire Cartesian product. -/
def blockWeightedSquare (q : RawSquare) : RawPoly :=
  scale q.weight (blockProduct (adjointFactor q) (ofFactor q))

theorem weightedSquare_eq_blockWeightedSquare : weightedSquare = blockWeightedSquare := by
  funext q
  exact congrArg (scale q.weight) (blockProduct_eq _ _).symm

end PolyCounterexample.Blueprint.ShortWitness.RawPoly
