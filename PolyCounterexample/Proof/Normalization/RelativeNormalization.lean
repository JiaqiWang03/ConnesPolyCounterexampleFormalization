module

public import PolyCounterexample.Spec.RelativeNormalization
public import PolyCounterexample.Proof.Normalization.ConditionalMedianStability
public import PolyCounterexample.Proof.Normalization.ReverseInclusion

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis

/-- Package conditional-median stability in the relative-normalization specification. -/
theorem conditional_median_stability_estimate : ConditionalMedianStability := by
  intro d hd C A F R hCA U hUC ν hν hν₁ hEA
  exact conditional_median_stability C A F R hCA U hUC hν hν₁ hEA

/-- Convert relative reverse near inclusion into the specification's projection-distance form. -/
theorem relative_reverse_estimate : RelativeReverseEstimate := by
  intro d hd A E C ν S P R hCE F s hs hν hν₁ hEA X hXA hnX
  have hrev := relative_reverse_inclusion S P R hCE F s hs hν hν₁ hEA
    (t := correctedScaleDeviation S P R hCE F s)
    ((rectHSNorm_nonneg d _).trans (le_max_left _ _)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨Y, hYE, hXY⟩ := hrev X hXA hnX
  exact (matrixTraceProjection_bestApproximation E X Y hYE).trans hXY

end PolyCounterexample.Normalization
