module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes11

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger11 :
    residualListBudget residualClasses11 = 83738988155521/1152000000000000 ∧
    residualClasses11.all residualClassZero = true ∧
    residualClasses11.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
