module

public import PolyCounterexample.Spec.MultiPolynomial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {R : Type*} [CommRing R] [StarRing R]

/-- Coefficients of the multivariable adjoint are starred coefficients at the reversed word. -/
@[simp] theorem multiAdjoint_coeff (p : MultiPolynomial n R) (w : MultiWord n) :
    (multiAdjoint p).coeff w = star (p.coeff (star w)) := rfl

/-- The multivariable adjoint preserves zero. -/
@[simp] theorem multiAdjoint_zero : multiAdjoint (0 : MultiPolynomial n R) = 0 := by ext; simp

/-- The multivariable adjoint preserves addition. -/
@[simp] theorem multiAdjoint_add (p q : MultiPolynomial n R) : multiAdjoint (p+q) = multiAdjoint p+multiAdjoint q := by
  ext; simp

/-- The multivariable adjoint reverses a monomial's word and stars its coefficient. -/
@[simp] theorem multiAdjoint_single (w : MultiWord n) (c : R) :
    multiAdjoint (MonoidAlgebra.single w c) = MonoidAlgebra.single (star w) (star c) := by
  classical
  ext v
  change star ((Finsupp.single w c) (star v)) = (Finsupp.single (star w) (star c)) v
  simp only [Finsupp.single_apply,apply_ite star,star_zero]
  congr 1
  exact propext ⟨fun he => by simpa using congrArg star he,fun he => by simpa using congrArg star he⟩

/-- The multivariable adjoint is involutive. -/
theorem multiAdjoint_involutive (p : MultiPolynomial n R) : multiAdjoint (multiAdjoint p) = p := by
  ext; simp

/-- The multivariable adjoint reverses multiplication. -/
theorem multiAdjoint_mul (p q : MultiPolynomial n R) : multiAdjoint (p*q) = multiAdjoint q*multiAdjoint p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => simp [add_mul,mul_add,hp,hr]
  | single w c =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q r hq hr => simp [mul_add,add_mul,hq,hr]
    | single v d => simp [MonoidAlgebra.single_mul_single,star_mul,mul_comm]

instance multiPolynomialStar : Star (MultiPolynomial n R) := ⟨multiAdjoint⟩

instance multiPolynomialStarRing : StarRing (MultiPolynomial n R) where
  star_involutive := multiAdjoint_involutive
  star_mul := multiAdjoint_mul
  star_add := multiAdjoint_add

/-- Every multivariable polynomial variable is selfadjoint. -/
@[simp] theorem star_multiVariable (j : Fin n) : star (multiVariable (R := R) j) = multiVariable j := by
  change multiAdjoint (MonoidAlgebra.single (FreeMonoid.of j) 1) = _
  rw [multiAdjoint_single,star_one]
  rfl

end PolyCounterexample
