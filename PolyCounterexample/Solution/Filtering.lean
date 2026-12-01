module

public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Spectral.SpectralFiltering

@[expose] public section
namespace PolyCounterexample.Checked

/-- The energy-iteration estimate for the blueprint's central filtering step. -/
theorem blueprint_energy_iteration : BlueprintEnergyIteration :=
  Spectral.blueprint_energy_iteration

/-- The spectral filtering estimate for finite matrix tuples. -/
theorem spectral_filtering_estimate : SpectralFilteringEstimate :=
  Spectral.spectral_filtering_estimate

end PolyCounterexample.Checked
