module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths
public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual.Classes06

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem residualPaths06 :
    residualClasses06.all residualPathsCheck = true ∧
    residualClasses06.all residualReducedCheck = true := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness
