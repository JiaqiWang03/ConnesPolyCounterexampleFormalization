module

public import PolyCounterexample.Spec.SectionFourHaar

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Bound the directed Haar defect by the square of a matrix near-inclusion constant. -/
theorem haarDefect_le_sq_of_near {d : ℕ} [NeZero d]
    (B A : StarSubalgebra ℂ (CMatrix d)) (μ : @Measure (unitary B) (borel _))
    [@IsProbabilityMeasure _ (borel _) μ] {ν : ℝ} (h : MatrixNearInclusion B A ν) :
    haarDefect B A μ ≤ ν^2 := by
  letI : MeasurableSpace (unitary B) := borel _
  unfold haarDefect
  apply (integral_mono_of_nonneg _ (integrable_const (ν^2)) _).trans_eq
  · simp
  · filter_upwards with u
    positivity
  · filter_upwards with u
    let U := matrixSubalgebraUnitary B u
    obtain ⟨Y, hY, hnear⟩ := h U.val u.val.property (matrixOpNorm_unitary_le U)
    exact pow_le_pow_left₀ (hsNorm_nonneg _) ((matrixTraceProjection_bestApproximation A _ Y hY).trans hnear) 2

end PolyCounterexample.Blueprint
