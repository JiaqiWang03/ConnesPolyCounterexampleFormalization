module

public import PolyCounterexample.Proof.Rigidity.RetainedToIntermediate
public import PolyCounterexample.Proof.Rigidity.RecoverySymmetries

@[expose] public section
namespace PolyCounterexample.Checked

/-- The retained relations recover the intermediate relation system. -/
theorem retained_to_intermediate : RetainedToIntermediateRecovery :=
  Rigidity.retained_to_intermediate

end PolyCounterexample.Checked
