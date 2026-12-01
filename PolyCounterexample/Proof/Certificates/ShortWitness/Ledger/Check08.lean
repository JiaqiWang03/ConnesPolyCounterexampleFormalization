module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes08

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger08 :
    residualListBudget residualClasses08 = 12476086940779/96000000000000 ∧
    residualClasses08.all residualClassZero = true ∧
    residualClasses08.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
