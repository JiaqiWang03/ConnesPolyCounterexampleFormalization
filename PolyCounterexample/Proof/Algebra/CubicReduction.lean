module

public import PolyCounterexample.Proof.Algebra.CubicTraceZero
public import PolyCounterexample.Proof.Algebra.CubicCyclic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis
variable {n : ℕ}

/-- The cubic trace-zero criterion needed in Proposition A.9 is proved using
only explicit selfadjoint 3×3 tests. -/
theorem cubic_part_cyclic (p : MultiPolynomial n ℂ) (hsa : star p = p)
    (hd : MultiDegreeLE p 3)
    (hpos : ∀ xs : Fin n → CMatrix 3, (∀ i, star (xs i) = xs i) →
      0 ≤ (normalizedTrace (multiEval (R := ℂ) xs p)).re) :
    multiHomogeneous 3 p ∈ multiCyclicSpan n := by
  apply CubicDetector.cubic_cyclic_of_coefficients _ (multiHomogeneous_homogeneous 3 p)
  exact CubicDetector.cyclic_coefficients_zero _ (multiHomogeneous_homogeneous 3 p)
    (cubic_matrix_trace_zero p hsa hd hpos)

/-- Removing the cubic part leaves a polynomial of degree at most two. -/
theorem cubic_remainder_degree (p : MultiPolynomial n ℂ) (hp : MultiDegreeLE p 3) :
    MultiDegreeLE (p-multiHomogeneous 3 p) 2 := by
  classical
  intro w hw
  have hn := Finsupp.mem_support_iff.mp hw
  by_contra hl
  have hpw : p.coeff w ≠ 0 := by
    intro he
    apply hn
    simp [MonoidAlgebra.coeff_sub,multiHomogeneous_coeff,he]
  have hd := hp w (Finsupp.mem_support_iff.mpr hpw)
  have he : w.length = 3 := by omega
  apply hn
  simp [MonoidAlgebra.coeff_sub,multiHomogeneous_coeff,he]

end PolyCounterexample
