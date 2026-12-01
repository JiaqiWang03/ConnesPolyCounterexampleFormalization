module

public import PolyCounterexample.Proof.Rigidity.RetainedFullRecovery

@[expose] public section
namespace PolyCounterexample.Checked

/-- Recovery of the intermediate relations from the retained system. -/
theorem intermediate_relation_recovery : IntermediateRelationRecovery :=
  Rigidity.intermediate_relation_recovery

/-- Full recovery of the original relations from the retained system. -/
theorem retained_full_recovery : RetainedFullRecovery :=
  Rigidity.retained_full_recovery

/-- Recovery of the intermediate relations in the 98-relation system. -/
theorem intermediate_relation_recovery98 : IntermediateRelationRecovery98 :=
  Rigidity.intermediate_relation_recovery98

/-- Full recovery for the 98-relation retained system. -/
theorem retained_full_recovery98 : RetainedFullRecovery98 :=
  Rigidity.retained_full_recovery98

end PolyCounterexample.Checked
