module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes09

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger09 :
    residualListBudget residualClasses09 = 20022545403011/230400000000000 ∧
    residualClasses09.all residualClassZero = true ∧
    residualClasses09.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
