module

public import PolyCounterexample.Proof.Matrix.Positivity
public import PolyCounterexample.Proof.Rigidity.BlueprintReflection
public import PolyCounterexample.Proof.Spectral.BlueprintReconstruction

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The revised blueprint reconstruction and normalization proofs imply the matrix trace bound. -/
theorem matrix_positive_of_blueprint
    (hReconstruction : BlueprintCommutantReconstruction)
    (hNormalization : Blueprint.QuantitativeNormalization) : MatrixPositive :=
  matrix_positive_of_reflection_estimate98
    (Rigidity.reflection_estimate98_of_blueprint hReconstruction hNormalization)

/-- The proved reconstruction theorem reduces the revised route to quantitative normalization. -/
theorem matrix_positive_of_blueprint_normalization
    (hNormalization : Blueprint.QuantitativeNormalization) : MatrixPositive :=
  matrix_positive_of_blueprint Spectral.blueprint_commutant_reconstruction hNormalization

end PolyCounterexample
