module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes04

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualPaths04 :
    residualClasses04.all residualPathsCheck = true ∧
    residualClasses04.all residualReducedCheck = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
