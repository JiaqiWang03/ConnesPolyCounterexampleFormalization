module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarMoments
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory TopologicalSpace
open scoped Matrix.Norms.L2Operator

/-- Normalize Haar measure on the compact unitary group of the actual subalgebra. -/
theorem exists_unitary_haar_probability {d : ℕ} [NeZero d] (B : StarSubalgebra ℂ (CMatrix d)) :
    letI : MeasurableSpace (unitary B) := borel _
    ∃ μ : Measure (unitary B), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant := by
  borelize ↥(unitary B)
  let : CompactSpace (unitary B) := isCompact_iff_compactSpace.mp
    (isCompact_unitary_of_finiteDimensional (R := B))
  let K : PositiveCompacts (unitary B) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.haarMeasure K, ⟨Measure.haarMeasure_self (K₀ := K)⟩, inferInstance⟩

end PolyCounterexample.Blueprint
