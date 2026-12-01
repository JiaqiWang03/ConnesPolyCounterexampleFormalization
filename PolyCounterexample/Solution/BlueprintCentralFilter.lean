module

public import PolyCounterexample.Proof.Normalization.BlueprintCentralFilter
public import PolyCounterexample.Proof.Normalization.BlueprintOneSidedMixing
public import PolyCounterexample.Proof.Spectral.BlueprintEnergyIteration
public import PolyCounterexample.Proof.Normalization.BlueprintNormalizationFromLemmas

@[expose] public section
namespace PolyCounterexample.Checked

/-- The central-filter estimate obtained from one-sided mixing and energy iteration. -/
theorem blueprint_central_filter : Blueprint.CentralFilter :=
  Blueprint.central_filter Normalization.blueprint_one_sided_mixing
    Spectral.blueprint_energy_iteration

/-- Quantitative normalization follows from a blueprint median comparison. -/
theorem blueprint_normalization_of_median (h : Blueprint.MedianComparison) :
    Blueprint.QuantitativeNormalization :=
  Blueprint.quantitative_normalization blueprint_central_filter h

end PolyCounterexample.Checked
