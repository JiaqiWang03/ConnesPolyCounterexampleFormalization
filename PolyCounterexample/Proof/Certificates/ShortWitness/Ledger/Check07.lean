module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes07

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger07 :
    residualListBudget residualClasses07 = 102653276366437/1152000000000000 ∧
    residualClasses07.all residualClassZero = true ∧
    residualClasses07.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
