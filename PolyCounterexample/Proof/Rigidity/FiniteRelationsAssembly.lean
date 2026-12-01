module

public import PolyCounterexample.Proof.Rigidity.GroupCommutatorBounds
public import PolyCounterexample.Proof.Spectral.FiniteFifthPowers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open Certificate ThomGame.Word FiniteRelations
variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Assemble the finite-family commutation tests from their generating families. -/
theorem finite_commutation_families (U : Generator → G) {ε : ℝ}
    (hz : ∀ i j, L.commDist (U (z i)) (U (z j)) ≤ ε)
    (hd : ∀ i j, L.commDist (U (d i)) (U (d j)) ≤ ε)
    (he : ∀ i j, L.commDist (U (e i)) (U (e j)) ≤ ε)
    (hcx : L.commDist (U c) (U x) ≤ ε) (hcy : L.commDist (U c) (U y) ≤ ε)
    (hdx : ∀ i, L.commDist (U (d i)) (U x) ≤ ε)
    (hey : ∀ i, L.commDist (U (e i)) (U y) ≤ ε)
    (hdz : ∀ i j, L.commDist (U (d i)) (U (z j)) ≤ ε)
    (hez : ∀ i j, L.commDist (U (e i)) (U (z j)) ≤ ε) :
    ∀ p ∈ commutationPairs, L.commDist (U p.1) (U p.2) ≤ ε := by
  have within (f : Fin 3 → Generator)
      (h : ∀ i j, L.commDist (U (f i)) (U (f j)) ≤ ε)
      (p) (hp : p ∈ withinPairs f) : L.commDist (U p.1) (U p.2) ≤ ε := by
    simp only [withinPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact h _ _
  intro p hp
  simp only [commutationPairs, List.mem_append, or_assoc] at hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · exact within z hz p hp
  · exact within d hd p hp
  · exact within e he p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hcx
    · exact hcy
  · obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hdx i
    · exact hey i
  · obtain ⟨i, _, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j, _, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hdz i j
    · exact hez i j

/-- Commutation, crossing, and fifth-power bounds imply every finite relation defect. -/
theorem finite_relations_of_bounds (U : Generator → G) {ε : ℝ}
    (hcomm : ∀ p ∈ commutationPairs, L.commDist (U p.1) (U p.2) ≤ ε)
    (hcross : ∀ i : Fin 7, L.dist (U (crossingA i)*U (crossingB i))
      (U (crossingQ i)*U (crossingB i)*U (crossingA i)) ≤ ε)
    (hpow : ∀ g ∈ basicEntries, L.value ((U g)^5) ≤ ε) :
    ∀ R ∈ equations, L.dist (eval U R.left) (eval U R.right) ≤ ε := by
  intro R hR
  simp only [equations, List.mem_append, or_assoc] at hR
  rcases hR with hR | hR | hR
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hR
    simpa [commuteEquation, eval, FreeGroup.lift_mk, InvariantLength.commDist] using hcomm p hp
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hR
    simpa [crossingEquation, eval, FreeGroup.lift_mk, mul_assoc] using hcross i
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hR
    simpa only [powerEquation, eval_replicate, eval_nil, L.dist_one_right] using hpow g hg

end PolyCounterexample.Rigidity
