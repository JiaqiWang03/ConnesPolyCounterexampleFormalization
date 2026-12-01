module

public import PolyCounterexample.Proof.Rigidity.Reflection

@[expose] public section
namespace PolyCounterexample.Checked

/-- The original full relation list has exactly 97 entries. -/
theorem full_relations_count : FullRelations.equations.length = 97 :=
  FullRelations.equations_length

/-- The reflection estimate for the original relation system. -/
theorem reflection_estimate : ReflectionEstimate :=
  Rigidity.reflection_estimate

/-- The enlarged full relation list has exactly 98 entries. -/
theorem full_relations_count98 : FullRelations.equations98.length = 98 :=
  FullRelations.equations98_length

/-- The reflection estimate for the 98-relation system. -/
theorem reflection_estimate98 : ReflectionEstimate98 :=
  Rigidity.reflection_estimate98

end PolyCounterexample.Checked
