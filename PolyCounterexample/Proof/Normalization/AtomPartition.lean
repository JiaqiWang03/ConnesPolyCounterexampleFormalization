module

public import PolyCounterexample.Proof.Normalization.PartitionExpectation
public import PolyCounterexample.Proof.Normalization.MarkovPartitionConstruction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open scoped BigOperators

/-- A finite partition into nonempty, pairwise disjoint blocks covering the state space. -/
structure FiniteAtomPartition (n : ℕ) where
  blocks : Finset (Finset (Fin n))
  disjoint : (blocks : Set (Finset (Fin n))).Pairwise Disjoint
  cover : blocks.biUnion id = Finset.univ
  nonempty : ∀ C ∈ blocks, C.Nonempty

namespace FiniteAtomPartition

variable {n : ℕ} (π : FiniteAtomPartition n)

theorem exists_block (i : Fin n) : ∃ C ∈ π.blocks, i ∈ C := by
  have hi : i ∈ π.blocks.biUnion id := π.cover ▸ Finset.mem_univ i
  exact Finset.mem_biUnion.mp hi

/-- The unique block of the partition containing a given index. -/
def blockOf (i : Fin n) : Finset (Fin n) := (π.exists_block i).choose

theorem blockOf_mem (i : Fin n) : π.blockOf i ∈ π.blocks := (π.exists_block i).choose_spec.1

theorem mem_blockOf (i : Fin n) : i ∈ π.blockOf i := (π.exists_block i).choose_spec.2

theorem blockOf_eq {C : Finset (Fin n)} (hC : C ∈ π.blocks) {i : Fin n} (hi : i ∈ C) : π.blockOf i = C := by
  by_contra hn
  exact Finset.disjoint_left.mp (π.disjoint (π.blockOf_mem i) hC hn) (π.mem_blockOf i) hi

def setoid : Setoid (Fin n) := Setoid.ker π.blockOf

theorem partitionClass_eq (i : Fin n) : FiniteProbability.partitionClass π.setoid i = π.blockOf i := by
  classical
  ext j
  simp only [FiniteProbability.partitionClass, Finset.mem_filter, Finset.mem_univ, true_and]
  change π.blockOf i = π.blockOf j ↔ j ∈ π.blockOf i
  constructor
  · intro h
    rw [h]
    exact π.mem_blockOf j
  · intro hj
    exact (π.blockOf_eq (π.blockOf_mem i) hj).symm

theorem sum_blocks (f : Fin n → ℝ) : (∑ C ∈ π.blocks, ∑ i ∈ C, f i) = ∑ i, f i := by
  rw [← Finset.sum_biUnion π.disjoint]
  change (∑ i ∈ π.blocks.biUnion id, f i) = _
  rw [π.cover]

theorem block_constant_average (μ : FiniteProbability n) (m : Finset (Fin n) → ℂ) :
    μ.partitionAverage π.setoid (fun i => m (π.blockOf i)) = fun i => m (π.blockOf i) := by
  apply μ.partitionAverage_fixed
  intro i j h
  exact congrArg m h

end FiniteAtomPartition

namespace FiniteReversibleMarkov

variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem partition_with_exceptional (B : Finset (Fin n)) (G : Finset (Finset (Fin n)))
    (hG : (G : Set (Finset (Fin n))).Pairwise Disjoint) (hcover : G.biUnion id = Bᶜ)
    (hne : ∀ C ∈ G, C.Nonempty) :
    ∃ π : FiniteAtomPartition n,
      (∀ C ∈ π.blocks, C = B ∨ C ∈ G) ∧
      (∑ C ∈ π.blocks, P.boundary C) ≤ (∑ C ∈ G, P.boundary C) + P.boundary B := by
  classical
  by_cases hB : B = ∅
  · subst B
    have hu : G.biUnion id = Finset.univ := by simpa using hcover
    refine ⟨⟨G, hG, hu, hne⟩, fun C hC => Or.inr hC, ?_⟩
    simp [boundary]
  · have hBG (C : Finset (Fin n)) (hC : C ∈ G) : Disjoint B C := by
      apply Finset.disjoint_left.mpr
      intro i hiB hiC
      have hi : i ∈ Bᶜ := hcover ▸ Finset.mem_biUnion.mpr ⟨C, hC, hiC⟩
      exact Finset.mem_compl.mp hi hiB
    have hBnot : B ∉ G := by
      intro hBG'
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hB
      exact Finset.disjoint_left.mp (hBG B hBG') hi hi
    let π : FiniteAtomPartition n := {
      blocks := insert B G
      disjoint := by
        rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        exact ⟨hG, fun C hC _ => hBG C hC⟩
      cover := by rw [Finset.biUnion_insert, hcover]; simp
      nonempty := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC
        · exact Finset.nonempty_iff_ne_empty.mpr hB
        · exact hne C hC }
    refine ⟨π, fun C hC => Finset.mem_insert.mp hC, ?_⟩
    change (∑ C ∈ insert B G, P.boundary C) ≤ _
    rw [Finset.sum_insert hBnot]
    linarith

theorem exists_low_boundary_partition (hP : P.positive) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hbudget : δ ≤ ρ^3 / 64)
    (hdefect : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (P.action f - P.action (P.action f)) ≤ δ) :
    ∃ (π : FiniteAtomPartition n) (B : Finset (Fin n)),
      μ.setMass B ≤ ρ^2 ∧ (∀ C ∈ π.blocks, C ≠ B → P.halfSetExpansion C) ∧
      (∑ C ∈ π.blocks, P.boundary C) ≤ 6 * ρ := by
  obtain ⟨B, hB, hgood⟩ := P.exists_small_exceptional_set hδ hρ hbudget hdefect
  obtain ⟨G, hG, hcover, hE, hb⟩ := P.ordinary_partition_exists hP hρ B hgood
  obtain ⟨π, hπ, hbound⟩ := P.partition_with_exceptional B G hG hcover (fun C hC => (hE C hC).1)
  refine ⟨π, B, hB, ?_, ?_⟩
  · intro C hC hCB
    exact (hE C ((hπ C hC).resolve_left hCB)).2
  · have hboundary := (P.boundary_le_mass B).trans hB
    nlinarith [sq_nonneg ρ]

end FiniteReversibleMarkov

end PolyCounterexample
