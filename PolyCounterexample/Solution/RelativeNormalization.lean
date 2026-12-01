module

public import PolyCounterexample.Proof.Normalization.RelativeNormalization

@[expose] public section
namespace PolyCounterexample.Checked

/-- Conditional stability of the median under the stated normalization hypotheses. -/
theorem conditional_median_stability : ConditionalMedianStability :=
  Normalization.conditional_median_stability_estimate

/-- The reverse estimate relating the normalized and original errors. -/
theorem relative_reverse_estimate : RelativeReverseEstimate :=
  Normalization.relative_reverse_estimate

end PolyCounterexample.Checked
