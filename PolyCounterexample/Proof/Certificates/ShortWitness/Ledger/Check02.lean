module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes02

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger02 :
    residualListBudget residualClasses02 = 11983552416829/576000000000000 ∧
    residualClasses02.all residualClassZero = true ∧
    residualClasses02.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
