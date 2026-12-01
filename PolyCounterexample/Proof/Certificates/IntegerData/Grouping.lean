module

public import PolyCounterexample.Proof.Certificates.IntegerData.CheckGram
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckCoefficients
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckPositions
public import PolyCounterexample.Proof.Certificates.IntegerData.ArithmeticSemantics
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.IntegerData

open scoped BigOperators

theorem gram_entry_eq (i j : Fin 121) :
    gramEntries.get (i.val * 121 + j.val) =
      ∑ r : Fin 121, (squares.get r.val).get i.val * (squares.get r.val).get j.val := by
  have hk : i.val * 121 + j.val < 14641 := by omega
  have h := gramChecked _ hk
  simp only [gramCheck, beq_iff_eq] at h
  have hd : (i.val * 121 + j.val) / 121 = i.val := by omega
  have hm : (i.val * 121 + j.val) % 121 = j.val := by omega
  rw [hd, hm, sumInts_eq_sum_fin] at h
  exact h

theorem grouped_difference_eq (c : Fin 5455) :
    residualNumerators.get c.val = ((coefficientGroups.get c.val).map differenceCoefficient).sum := by
  have h := coefficientsChecked c.val c.isLt
  simp only [Bool.and_eq_true, coefficientCheck, beq_iff_eq] at h
  exact h.1.1

theorem root_word_length (c : Fin 5455) : (roots.get c.val).length ≤ 4 := by
  have h := coefficientsChecked c.val c.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem bucket_entry (c : Fin 5455) (j : Fin (coefficientGroups.get c.val).length) :
    (coefficientGroups.get c.val)[j.val] < 14641 ∧
    productClasses.get ((coefficientGroups.get c.val)[j.val]) = c.val ∧
    groupPositions.get ((coefficientGroups.get c.val)[j.val]) = j.val := by
  have h := coefficientsChecked c.val c.isLt
  simp only [Bool.and_eq_true] at h
  have hg := h.1.2
  simp only [groupCheck, List.all_eq_true] at hg
  have hm : ((coefficientGroups.get c.val)[j.val], j.val) ∈
      (coefficientGroups.get c.val).zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_some_iff.mpr ⟨j.isLt, rfl⟩
  have he := hg _ hm
  simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] using he

theorem bucket_nodup (c : Fin 5455) : (coefficientGroups.get c.val).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b hab
  apply Fin.ext
  have ha := (bucket_entry c a).2.2
  have hb := (bucket_entry c b).2.2
  change groupPositions.get ((coefficientGroups.get c.val).get a) = a.val at ha
  rw [hab] at ha
  exact ha.symm.trans hb

theorem bucket_mem_iff (c : Fin 5455) (k : ℕ) :
    k ∈ coefficientGroups.get c.val ↔ k < 14641 ∧ productClasses.get k = c.val := by
  constructor
  · intro hk
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hk
    have h := bucket_entry c j
    have hh : (coefficientGroups.get c.val).get j < 14641 ∧
        productClasses.get ((coefficientGroups.get c.val).get j) = c.val := ⟨h.1, h.2.1⟩
    simpa only [hj] using hh
  · rintro ⟨hk, hclass⟩
    have h := positionsChecked k hk
    simp only [Bool.and_eq_true, positionCheck, decide_eq_true_eq, beq_iff_eq] at h
    have hget := h.1.2
    rw [hclass] at hget
    exact List.mem_of_getElem? hget

theorem bucket_finset (c : Fin 5455) :
    (coefficientGroups.get c.val).toFinset =
      (Finset.range 14641).filter (fun k => productClasses.get k = c.val) := by
  ext k
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, bucket_mem_iff]

theorem product_class_bound (k : ℕ) (hk : k < 14641) : productClasses.get k < 5455 := by
  have h := positionsChecked k hk
  simp only [Bool.and_eq_true, positionCheck, decide_eq_true_eq] at h
  exact h.1.1

/-- Summing over residual classes and their buckets partitions the sum over all basis pairs. -/
theorem grouping_sum {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ c ∈ Finset.range 5455, ((coefficientGroups.get c).map f).sum) =
      ∑ k ∈ Finset.range 14641, f k := by
  calc
    _ = ∑ c ∈ Finset.range 5455,
        ∑ k ∈ (Finset.range 14641).filter (fun k => productClasses.get k = c), f k := by
      apply Finset.sum_congr rfl
      intro c hc
      have hc' : c < 5455 := Finset.mem_range.mp hc
      rw [← List.sum_toFinset f (bucket_nodup ⟨c, hc'⟩), bucket_finset ⟨c, hc'⟩]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun k hk => Finset.mem_range.mpr (product_class_bound k (Finset.mem_range.mp hk))) f

/-- Regrouping basis-pair contributions by residual class gives the residual-weighted sum. -/
theorem grouping_weighted_sum (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range 14641, (differenceCoefficient k : ℝ) * a (productClasses.get k)) =
      ∑ c ∈ Finset.range 5455, (residualNumerators.get c : ℝ) * a c := by
  rw [← grouping_sum]
  apply Finset.sum_congr rfl
  intro c hc
  have hc' : c < 5455 := Finset.mem_range.mp hc
  have hcast : ((coefficientGroups.get c).map (fun k => (differenceCoefficient k : ℝ))).sum =
      (residualNumerators.get c : ℝ) := by
    have h := grouped_difference_eq ⟨c, hc'⟩
    simpa [map_list_sum, List.map_map, Function.comp_def] using
      congrArg (Int.castRingHom ℝ) h.symm
  calc
    _ = ((coefficientGroups.get c).map (fun k => (differenceCoefficient k : ℝ) * a c)).sum := by
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [(bucket_mem_iff ⟨c, hc'⟩ k).mp hk |>.2]
    _ = ((coefficientGroups.get c).map (fun k => (differenceCoefficient k : ℝ))).sum * a c := by
      exact List.sum_map_mul_right _ _ _
    _ = _ := by rw [hcast]

end PolyCounterexample.Certificate.IntegerData
