module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes13

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger13 :
    residualListBudget residualClasses13 = 4252105430609/144000000000000 ∧
    residualClasses13.all residualClassZero = true ∧
    residualClasses13.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
