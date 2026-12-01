module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarBounds
public import PolyCounterexample.Proof.Normalization.BlueprintHaarIntegral
public import PolyCounterexample.Proof.Normalization.BlueprintHaarUniform

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Lemma 4.6, including the two directed Haar defects and the full contraction ball. -/
theorem blueprint_haar_overlap : HaarOverlap := by
  intro d _ A B P Q
  borelize ↥(unitary A)
  borelize ↥(unitary B)
  intro μA μB hA hA' hB hB'
  constructor
  · refine ⟨haarOverlapCoefficient A B P Q, haarOverlapCoefficient_bounds A B P Q, ?_, ?_⟩
    · rw [haarDefect_eq B A Q μB]
      exact haar_defect_ledger A B P Q
    · rw [haarDefect_eq A B P μA]
      exact haar_reverse_defect_ledger A B P Q
  · exact haarOverlap_uniform A B Q μB hB hB'

end PolyCounterexample.Blueprint
