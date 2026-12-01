module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes06

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger06 :
    residualListBudget residualClasses06 = 76308856930949/1152000000000000 ∧
    residualClasses06.all residualClassZero = true ∧
    residualClasses06.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
