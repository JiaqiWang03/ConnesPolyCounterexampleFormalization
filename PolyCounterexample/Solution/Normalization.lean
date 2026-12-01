module

public import PolyCounterexample.Proof.Normalization.QuantitativeNormalization

@[expose] public section
namespace PolyCounterexample.Checked

/-- The quantitative normalization estimate for approximately commuting matrices. -/
theorem quantitative_normalization : QuantitativeNormalization :=
  Normalization.quantitative_normalization

end PolyCounterexample.Checked
