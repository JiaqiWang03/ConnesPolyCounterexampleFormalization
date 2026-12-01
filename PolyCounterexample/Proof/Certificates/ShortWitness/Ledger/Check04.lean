module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes04

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger04 :
    residualListBudget residualClasses04 = 598047521659/7680000000000 ∧
    residualClasses04.all residualClassZero = true ∧
    residualClasses04.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
