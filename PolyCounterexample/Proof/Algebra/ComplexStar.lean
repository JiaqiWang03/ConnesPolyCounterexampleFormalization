module

public import PolyCounterexample.Proof.Algebra.ComplexEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The complex polynomial adjoint preserves negation. -/
@[simp] theorem complex_adjoint_neg (p : ComplexPolynomial) : adjoint (-p) = -adjoint p := by
  ext; simp

/-- The complex polynomial adjoint preserves subtraction. -/
@[simp] theorem complex_adjoint_sub (p q : ComplexPolynomial) : adjoint (p-q) = adjoint p-adjoint q := by
  simp [sub_eq_add_neg]

/-- The complex polynomial adjoint preserves one. -/
@[simp] theorem complex_adjoint_one : adjoint (1 : ComplexPolynomial) = 1 := by
  change adjoint (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  simp

/-- The complex polynomial adjoint reverses multiplication. -/
@[simp] theorem complex_adjoint_mul (p q : ComplexPolynomial) : adjoint (p*q) = adjoint q*adjoint p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr => simp [add_mul,mul_add,hp,hr]
  | single w c =>
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add q r hq hr => simp [mul_add,add_mul,hq,hr]
    | single v d => simp [MonoidAlgebra.single_mul_single,star_mul]

/-- The complex polynomial adjoint is involutive. -/
@[simp] theorem complex_adjoint_involutive (p : ComplexPolynomial) : adjoint (adjoint p) = p := by
  ext; simp

/-- Each complex polynomial variable is selfadjoint. -/
@[simp] theorem complex_adjoint_variable (j : Fin 6) : adjoint (complexVariable j) = complexVariable j := by
  rw [complexVariable,complex_adjoint_single,star_one]
  rfl

/-- Embeds a word into the complex group algebra. -/
def complexWord : Word →* ComplexPolynomial := MonoidAlgebra.of ℂ Word

/-- The adjoint of a complex word monomial is the reversed word monomial. -/
@[simp] theorem complex_adjoint_word (w : Word) : adjoint (complexWord w) = complexWord (star w) := by
  change adjoint (MonoidAlgebra.single w 1) = MonoidAlgebra.single (star w) 1
  simp

/-- Complexification intertwines the integral adjoint with the complex star. -/
theorem complexify_adjoint (p : NCPolynomial ℤ) : complexify (adjoint p) = adjoint (complexify p) := by
  ext w
  simp [complexify,MonoidAlgebra.coeff_mapRingHom]

/-- The complexified fixed polynomial is Hermitian. -/
theorem fComplex_hermitian : IsHermitian fComplex := by
  change adjoint (complexify f) = complexify f
  rw [← complexify_adjoint]
  exact congrArg complexify (polynomial_hermitian M)

end PolyCounterexample
