module

public import PolyCounterexample.Proof.Rigidity.FullRelations
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.FullRelations

open ThomGame.Word ThomGame.Analysis

/-- Assemble full defects from finite, integer, compression, and centralization components. -/
theorem defects_of_components {n : ℕ} (U : Generator → UnitaryMatrix n) (ε : ℝ)
    (hfinite : FiniteRelations.Defects (finiteTuple U) ε)
    (hinteger : ∀ i : Fin 15, unitaryLength (eval (actionTuple U) (IntegerRelations.relator i)) ≤ ε)
    (hcompression : ∀ i : Fin 6, ∀ g : Fin 5,
      unitaryDist (U (actionGenerator i)*U (basic g))
        ((if basic g = z (actionPair i).2 then eval U (targetWord i) else U (basic g))*U (actionGenerator i)) ≤ ε)
    (hcentral : ∀ g : Fin 5, unitaryDist (U v*U (basic g)) (U (basic g)*U v) ≤ ε) :
    Defects U ε := by
  intro R hR
  simp only [equations, List.mem_append, or_assoc] at hR
  rcases hR with hR | hR | hR | hR
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    simpa only [finiteEquation, eval_map, finiteTuple] using hfinite r hr
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hR
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    let j : Fin 15 := ⟨i.val, by simpa [IntegerRelations.relators] using i.isLt⟩
    have hj : IntegerRelations.relator j = r := hi
    have he := hinteger j
    rw [hj] at he
    simpa only [integerEquation, eval_map, eval_nil, actionTuple, unitaryLength] using he
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hR
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hi
    simpa only [compressionEquation, eval_append, eval_generator, apply_ite] using hcompression i g
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hR
    simpa only [centralizationEquation, eval_append, eval_generator] using hcentral g

end PolyCounterexample.FullRelations
