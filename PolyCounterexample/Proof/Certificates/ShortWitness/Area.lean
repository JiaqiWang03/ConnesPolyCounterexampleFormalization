module

public import PolyCounterexample.Proof.Certificates.ShortArea
public import PolyCounterexample.Proof.Certificates.ShortWitness.ResidualSemantics

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

/-- The comparison word of every entry in the concrete packet has defect at most
thirteen times the common bound on the fifteen integer relators. -/
theorem residualComparison_area {G : Type*} [Group G] (L : Certificate.InvariantLength G)
    (V : Fin 6 → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hrel : ∀ i, L.value (ThomGame.Word.eval V (IntegerRelations.relator i)) ≤ ε)
    {c : RawResidualClass} (hc : c ∈ rawResidualClasses)
    {t : RawResidualTerm} (ht : t ∈ c.terms) :
    L.value (FreeGroup.lift V (c.representative.toGroup⁻¹ * t.word.toGroup)) ≤ 13 * ε := by
  have h := List.all_eq_true.mp rawResidual_paths c hc
  obtain ⟨hl, he⟩ := (by
    simpa only [RawResidualClass.pathCheck, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] using h :
    ∀ s ∈ c.terms, s.path.length ≤ 13 ∧
      c.pathSemantics s = c.representative.toGroup⁻¹ * s.word.toGroup) t ht
  apply short_area_bound L V hε hrel _ _ (t.path.map RawRelatorFactor.semantics)
  · simpa only [List.length_map] using hl
  · simpa only [List.map_map, Function.comp_def, RawResidualClass.pathSemantics] using he

end PolyCounterexample.Blueprint.ShortWitness
