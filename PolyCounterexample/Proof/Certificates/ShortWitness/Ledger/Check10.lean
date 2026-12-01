module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes10

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger10 :
    residualListBudget residualClasses10 = 14807926100987/230400000000000 ∧
    residualClasses10.all residualClassZero = true ∧
    residualClasses10.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
