module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes14

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger14 :
    residualListBudget residualClasses14 = 14491837441841/576000000000000 ∧
    residualClasses14.all residualClassZero = true ∧
    residualClasses14.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
