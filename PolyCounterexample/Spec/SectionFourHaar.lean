module

public import PolyCounterexample.Spec.SectionFour
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The mean squared distance from unitaries in `B` to their projections onto `A`. -/
def haarDefect {d : ℕ} [NeZero d] (B A : StarSubalgebra ℂ (CMatrix d))
    (μ : @Measure (unitary B) (borel _)) : ℝ :=
  letI : MeasurableSpace (unitary B) := borel _
  ∫ u, hsNorm ((matrixSubalgebraUnitary B u).val -
    matrixTraceProjection A (matrixSubalgebraUnitary B u).val)^2 ∂μ

/-- The identity projection of one simple summand in a block decomposition. -/
def summandProjection {d : ℕ} (A : StarSubalgebra ℂ (CMatrix d))
    (P : MatrixSubalgebraStarBlocks A) (i : Fin P.count) : CMatrix d :=
  ∑ a, (matrixStarBlockUnit A P i a a : CMatrix d)

/-- The dimension-to-multiplicity ratio of one simple summand. -/
def summandScale {d : ℕ} (A : StarSubalgebra ℂ (CMatrix d))
    (P : MatrixSubalgebraStarBlocks A) (i : Fin P.count) : ℝ :=
  (P.size i : ℝ) / matrixStarRepresentationMultiplicity A P A.subtype i

/-- `lem:haaroverlap`. The measures are normalized left Haar measures on the Borel
unitary groups. Both defects use the same coefficients and actual summand traces. -/
def HaarOverlap : Prop :=
  ∀ (d : ℕ) [NeZero d] (A B : StarSubalgebra ℂ (CMatrix d))
    (P : MatrixSubalgebraStarBlocks A) (Q : MatrixSubalgebraStarBlocks B),
    letI : MeasurableSpace (unitary A) := borel _
    letI : MeasurableSpace (unitary B) := borel _
    ∀ (μA : Measure (unitary A)) (μB : Measure (unitary B)),
    IsProbabilityMeasure μA → μA.IsMulLeftInvariant →
    IsProbabilityMeasure μB → μB.IsMulLeftInvariant →
    let w := fun i j ↦ (normalizedTrace (summandProjection A P i * summandProjection B Q j)).re
    (∃ c : Fin P.count → Fin Q.count → ℝ,
      (∀ i j, 0 ≤ c i j ∧ c i j ≤ w i j * min (summandScale A P i) (summandScale B Q j)) ∧
      haarDefect B A μB = ∑ i, ∑ j, (w i j - c i j / summandScale B Q j) ∧
      haarDefect A B μA = ∑ i, ∑ j, (w i j - c i j / summandScale A P i)) ∧
    ∀ b ∈ B, matrixOpNorm b ≤ 1 →
      hsNorm (b - matrixTraceProjection A b) ≤ 2 * Real.sqrt (haarDefect B A μB)

end PolyCounterexample.Blueprint
