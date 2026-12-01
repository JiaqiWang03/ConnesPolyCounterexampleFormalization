module

public import PolyCounterexample.Spec.FormalQuartic
public import PolyCounterexample.Spec.MultiDegree
public import PolyCounterexample.Proof.Algebra.CoefficientNorm

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The formal-alphabet claims of A.6 and B.1–B.2: the specified integer
polynomial, its exact primitive expansion, degree and coefficient bound. -/
def QuarticFormalPresentation : Prop :=
  formalPrimitiveExpansion formalFFlat = fFlat ∧
  MultiDegreeLE formalFFlat 4 ∧
  0 < formalCoefficientBound ∧
  (formalCoefficientBound:ℝ) = 3+(4930/7:ℝ)*(omegaFlat:ℝ) ∧
  coefficientNorm formalFFlat ≤ (formalCoefficientBound:ℝ)

end PolyCounterexample.Quartic
