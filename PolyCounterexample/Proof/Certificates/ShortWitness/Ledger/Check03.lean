module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes03

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger03 :
    residualListBudget residualClasses03 = 37553618177449/1152000000000000 ∧
    residualClasses03.all residualClassZero = true ∧
    residualClasses03.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
