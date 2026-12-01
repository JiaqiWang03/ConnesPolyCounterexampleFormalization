module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes00

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualLedger00 :
    residualListBudget residualClasses00 = 474663921539/38400000000000 ∧
    residualClasses00.all residualClassZero = true ∧
    residualClasses00.all residualClassShort = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
