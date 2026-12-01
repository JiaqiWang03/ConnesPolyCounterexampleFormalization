module

public import PolyCounterexample.Proof.Algebra.CoefficientNorm
public import PolyCounterexample.Proof.Algebra.MultiStarScalar
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {R : Type*} [NormedCommRing R] [StarRing R] [NormedStarGroup R]

/-- The star operation preserves the coefficient norm. -/
theorem coefficientNorm_star (p : MultiPolynomial n R) : coefficientNorm (star p) = coefficientNorm p := by
  change coefficientNorm (multiAdjoint p) = _
  simp only [coefficientNorm,multiAdjoint,MonoidAlgebra.coeff_ofCoeff,Finsupp.sum_equivMapDomain]
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp only [norm_star]

end PolyCounterexample
