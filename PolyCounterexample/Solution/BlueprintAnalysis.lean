module

public import PolyCounterexample.Proof.Spectral.BlueprintExpandingBlocks
public import PolyCounterexample.Proof.Spectral.BlueprintReconstruction
public import PolyCounterexample.Solution.BlueprintCentralFilter
public import PolyCounterexample.Proof.Normalization.BlueprintHaarOverlap
public import PolyCounterexample.Proof.Normalization.BlueprintMedianComparison

@[expose] public section
namespace PolyCounterexample.Checked

/-- The expanding-block estimates required by the blueprint. -/
theorem blueprint_expanding_blocks : BlueprintExpandingBlocks :=
  Spectral.blueprint_expanding_blocks

/-- The blueprint's commutant-reconstruction estimate. -/
theorem blueprint_commutant_reconstruction : BlueprintCommutantReconstruction :=
  Spectral.blueprint_commutant_reconstruction

/-- The one-sided mixing estimate for matrix Markov operators. -/
theorem blueprint_one_sided_mixing : Blueprint.OneSidedMixing :=
  Normalization.blueprint_one_sided_mixing

/-- The Haar-overlap bounds used to compare blueprint medians. -/
theorem blueprint_haar_overlap : Blueprint.HaarOverlap :=
  Blueprint.blueprint_haar_overlap

/-- Existence, uniqueness, and comparison bounds for the blueprint median. -/
theorem blueprint_median_comparison : Blueprint.MedianComparison :=
  Blueprint.median_comparison

/-- Unconditional quantitative normalization for the blueprint. -/
theorem blueprint_normalization : Blueprint.QuantitativeNormalization :=
  Blueprint.quantitative_normalization_unconditional

end PolyCounterexample.Checked
