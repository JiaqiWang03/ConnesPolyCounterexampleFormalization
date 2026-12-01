module

public import PolyCounterexample.Proof.Normalization.WeightedCutGeometry
import Mathlib.Tactic

/-! Least-mass recursive cuts. Each ordinary block has the required weighted
half-set expansion, and the total boundary is charged when an edge is cut. -/

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Every subset of at most half the block mass has the required boundary expansion. -/
def halfSetExpansion (C : Finset (Fin n)) : Prop :=
  ∀ Q : Finset (Fin n), Q ⊆ C → μ.setMass Q ≤ μ.setMass C / 2 →
    μ.setMass Q / 36 ≤ P.boundary Q

theorem partition_of_regularizable_cuts {ρ : ℝ} (hρ : 0 ≤ ρ) (R : Finset (Fin n))
    (hreg : ∀ S : Finset (Fin n), S ⊆ R → P.boundary S < μ.setMass S / 36 →
      ∃ U : Finset (Fin n), μ.setMass (symmDiff U S) ≤ μ.setMass S / 4 ∧
        P.boundary U ≤ ρ * μ.setMass U) :
    ∃ G : Finset (Finset (Fin n)),
      (G : Set (Finset (Fin n))).Pairwise Disjoint ∧ G.biUnion id = R ∧
      (∀ C ∈ G, C.Nonempty ∧ P.halfSetExpansion C) ∧
      (∑ C ∈ G, P.boundary C) ≤ P.boundary R + (10/3:ℝ) * ρ * μ.setMass R := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hR : R = ∅
    · subst R
      exact ⟨∅, by simp, by simp, by simp, by simp [boundary, FiniteProbability.setMass]⟩
    let sparse := R.powerset.filter (fun S => P.boundary S < μ.setMass S / 36)
    by_cases hex : sparse.Nonempty
    · obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image sparse μ.setMass hex
      have hSR : S ⊆ R := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hsparse : P.boundary S < μ.setMass S / 36 := (Finset.mem_filter.mp hS).2
      have hSmass : 0 < μ.setMass S := by linarith [P.boundary_nonneg S]
      obtain ⟨U, hclose, hboundary⟩ := hreg S hSR hsparse
      let C := R ∩ U
      let R' := R \ U
      have hm := μ.cut_inter_mass_bounds hSR hclose
      have hCpos : 0 < μ.setMass C := by dsimp [C]; linarith [hm.1]
      have hCne : C.Nonempty := by
        by_contra hn
        have hz := Finset.not_nonempty_iff_eq_empty.mp hn
        rw [hz, μ.setMass_empty] at hCpos
        exact lt_irrefl _ hCpos
      have hCexp : P.halfSetExpansion C := by
        intro Q hQC hQhalf
        by_contra hnot
        have hbad : P.boundary Q < μ.setMass Q / 36 := lt_of_not_ge hnot
        have hQmem : Q ∈ sparse := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hQC.trans Finset.inter_subset_left), hbad⟩
        have hQmin := hmin Q hQmem
        dsimp [C] at hQhalf
        linarith [hm.2.1]
      have hRsub : R' ⊂ R := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        obtain ⟨i, hi⟩ := hCne
        have hiR : i ∈ R := (Finset.mem_inter.mp hi).1
        have hiU : i ∈ U := (Finset.mem_inter.mp hi).2
        rw [← heq] at hiR
        exact (Finset.mem_sdiff.mp hiR).2 hiU
      have hreg' : ∀ S : Finset (Fin n), S ⊆ R' → P.boundary S < μ.setMass S / 36 →
          ∃ U : Finset (Fin n), μ.setMass (symmDiff U S) ≤ μ.setMass S / 4 ∧
            P.boundary U ≤ ρ * μ.setMass U :=
        fun S hS => hreg S (hS.trans Finset.sdiff_subset)
      obtain ⟨G, hGdis, hGunion, hGexp, hGbound⟩ := ih R' hRsub hreg'
      have hCG (Q : Finset (Fin n)) (hQ : Q ∈ G) : Disjoint C Q := by
        apply Finset.disjoint_left.mpr
        intro i hiC hiQ
        have hiR' : i ∈ R' := hGunion ▸ Finset.mem_biUnion.mpr ⟨Q, hQ, hiQ⟩
        exact (Finset.mem_sdiff.mp hiR').2 (Finset.mem_inter.mp hiC).2
      have hCnot : C ∉ G := by
        intro hC
        obtain ⟨i, hi⟩ := hCne
        exact Finset.disjoint_left.mp (hCG C hC) hi hi
      refine ⟨insert C G, ?_, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        exact ⟨hGdis, fun Q hQ _ => hCG Q hQ⟩
      · rw [Finset.biUnion_insert, hGunion]
        dsimp [C, R']
        ext i
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨hCne, hCexp⟩
        · exact hGexp Q hQ
      · rw [Finset.sum_insert hCnot]
        have hb := P.boundary_split_le R U
        have hmU := mul_le_mul_of_nonneg_left hm.2.2 hρ
        have hmR := μ.setMass_inter_add_sdiff R U
        have hbU : P.boundary U ≤ (5/3:ℝ) * ρ * μ.setMass C := by
          dsimp [C]
          nlinarith
        dsimp [C, R'] at hGbound ⊢
        nlinarith
    · have hstop : ∀ S : Finset (Fin n), S ⊆ R → μ.setMass S / 36 ≤ P.boundary S := by
        intro S hSR
        by_contra hn
        exact hex ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSR, lt_of_not_ge hn⟩⟩
      refine ⟨{R}, by simp, by simp, ?_, ?_⟩
      · intro C hC
        have heq : C = R := Finset.mem_singleton.mp hC
        subst C
        exact ⟨Finset.nonempty_iff_ne_empty.mpr hR, fun S hS _ => hstop S hS⟩
      · simp only [Finset.sum_singleton]
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hρ) (μ.setMass_nonneg R))

/-- Partition the complement of the exceptional set into expanding blocks with small total boundary. -/
theorem ordinary_partition_exists (hP : P.positive) {ρ : ℝ} (hρ : 0 < ρ)
    (B : Finset (Fin n))
    (hgood : ∀ S : Finset (Fin n), Disjoint S B →
      μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) ≤
        (ρ^2 / 64) * Real.sqrt (μ.setMass S)) :
    ∃ G : Finset (Finset (Fin n)),
      (G : Set (Finset (Fin n))).Pairwise Disjoint ∧ G.biUnion id = Bᶜ ∧
      (∀ C ∈ G, C.Nonempty ∧ P.halfSetExpansion C) ∧
      (∑ C ∈ G, P.boundary C) ≤ P.boundary B + (10/3:ℝ) * ρ := by
  obtain ⟨G, hG, hu, hE, hb⟩ := P.partition_of_regularizable_cuts hρ.le Bᶜ
    (fun S hS hsparse => P.exists_regularized_cut hP hρ hsparse (hgood S
      (Finset.disjoint_left.mpr (fun i hi hiB => Finset.mem_compl.mp (hS hi) hiB))))
  refine ⟨G, hG, hu, hE, hb.trans ?_⟩
  rw [P.boundary_compl]
  have hm := mul_le_mul_of_nonneg_left (μ.setMass_le_one Bᶜ)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10/3) hρ.le)
  linarith

end PolyCounterexample.FiniteReversibleMarkov
