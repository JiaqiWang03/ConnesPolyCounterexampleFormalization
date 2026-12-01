module

public import PolyCounterexample.Proof.Normalization.WeightedCutGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

variable {n : ℕ} (μ : FiniteProbability n)

/-- Choose a value of `f` on a nonempty set with both strict tails of mass at most one half. -/
theorem exists_weighted_median (C : Finset (Fin n)) (hC : C.Nonempty) (f : Fin n → ℝ) :
    ∃ i ∈ C, μ.setMass (C.filter (fun j => f j < f i)) ≤ μ.setMass C / 2 ∧
      μ.setMass (C.filter (fun j => f i < f j)) ≤ μ.setMass C / 2 := by
  classical
  let L (t : ℝ) := C.filter (fun j => f j < t)
  let A := C.filter (fun i => μ.setMass (L (f i)) ≤ μ.setMass C / 2)
  have hA : A.Nonempty := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image C f hC
    have hL : L (f i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact (not_lt_of_ge (hmin j (Finset.mem_filter.mp hj).1)) (Finset.mem_filter.mp hj).2
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    rw [hL, μ.setMass_empty]
    exact div_nonneg (μ.setMass_nonneg C) (by norm_num)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A f hA
  refine ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2, ?_⟩
  let B := C.filter (fun j => f i < f j)
  change μ.setMass B ≤ μ.setMass C / 2
  by_contra hn
  have hBmass : 0 < μ.setMass B := by linarith [μ.setMass_nonneg C]
  have hB : B.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, μ.setMass_empty] at hBmass
    exact lt_irrefl _ hBmass
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image B f hB
  have hsub : L (f j) ⊆ C \ B := by
    intro k hk
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hk).1, ?_⟩
    intro hkB
    exact (not_lt_of_ge (hmin k hkB)) (Finset.mem_filter.mp hk).2
  have hmass := μ.setMass_mono hsub
  have hsum := μ.setMass_inter_add_sdiff C B
  have hCB : C ∩ B = B := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  rw [hCB] at hsum
  have hjA : j ∈ A := Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hj).1, by linarith⟩
  exact (not_lt_of_ge (hmax j hjA)) (Finset.mem_filter.mp hj).2

end PolyCounterexample.FiniteProbability
