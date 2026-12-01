module

public import PolyCounterexample.Proof.Algebra.MultiStar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- The multivariable star acts by conjugation on complex scalar multiples. -/
theorem multiStar_smul (c : R) (p : MultiPolynomial n R) : star (c • p) = star c • star p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add,star_add,hp,hq]
  | single w b =>
    change multiAdjoint (c • MonoidAlgebra.single w b) = star c • multiAdjoint (MonoidAlgebra.single w b)
    simp only [MonoidAlgebra.smul_single,multiAdjoint_single,smul_eq_mul,star_mul,mul_comm]

end PolyCounterexample
