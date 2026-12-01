module

public import PolyCounterexample.Spec.QuadraticModule
public import PolyCounterexample.Proof.Algebra.GroupEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- The complex polynomial adjoint preserves zero. -/
@[simp] theorem complex_adjoint_zero : adjoint (0 : ComplexPolynomial) = 0 := by
  ext; simp

/-- The complex polynomial adjoint preserves addition. -/
@[simp] theorem complex_adjoint_add (p q : ComplexPolynomial) : adjoint (p+q) = adjoint p+adjoint q := by
  ext; simp

/-- The adjoint of a monomial reverses its word and stars its coefficient. -/
@[simp] theorem complex_adjoint_single (w : Word) (c : ℂ) :
    adjoint (MonoidAlgebra.single w c) = MonoidAlgebra.single (star w) (star c) := by
  ext v
  simp only [adjoint_coeff,MonoidAlgebra.coeff_single,Finsupp.single_apply,apply_ite star,star_zero]
  congr 1
  exact propext ⟨fun he => by simpa using congrArg star he,
    fun he => by simpa using congrArg star he⟩

/-- Evaluates a complex noncommutative polynomial at a six-tuple of algebra elements. -/
def evalComplex {A : Type*} [Ring A] [Algebra ℂ A] (xs : Fin 6 → A) : ComplexPolynomial →ₐ[ℂ] A :=
  MonoidAlgebra.lift ℂ A Word (FreeMonoid.lift xs)

/-- Complex evaluation of a monomial is scalar multiplication by the evaluated word. -/
theorem evalComplex_single {A : Type*} [Ring A] [Algebra ℂ A] (xs : Fin 6 → A) (w : Word) (c : ℂ) :
    evalComplex xs (MonoidAlgebra.single w c) = c • FreeMonoid.lift xs w :=
  MonoidAlgebra.lift_single _ _ _

/-- Complex evaluation intertwines polynomial adjoints with the star operation. -/
theorem evalComplex_adjoint {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (xs : Fin 6 → A) (hxs : ∀ j, star (xs j) = xs j) (p : ComplexPolynomial) :
    evalComplex xs (adjoint p) = star (evalComplex xs p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single w c => rw [complex_adjoint_single,evalComplex_single,evalComplex_single,
      eval_word_star xs hxs,star_smul]

/-- Complex evaluation of a complexified integral polynomial agrees with group evaluation. -/
theorem evalComplex_complexify {A : Type*} [Ring A] [Algebra ℂ A]
    (xs : Fin 6 → A) (p : NCPolynomial ℤ) : evalComplex xs (complexify p) = eval xs p :=
  MonoidAlgebra.lift_mapRingHom_algebraMap (FreeMonoid.lift xs) p

/-- Complex evaluation sends each polynomial variable to its assigned value. -/
@[simp] theorem evalComplex_variable {A : Type*} [Ring A] [Algebra ℂ A]
    (xs : Fin 6 → A) (j : Fin 6) : evalComplex xs (complexVariable j) = xs j := by
  simp [complexVariable,evalComplex_single]

/-- Complex evaluation sends constants to their algebra-map images. -/
@[simp] theorem evalComplex_constant {A : Type*} [Ring A] [Algebra ℂ A]
    (xs : Fin 6 → A) (c : ℂ) : evalComplex xs (complexConstant c) = algebraMap ℂ A c :=
  (evalComplex xs).commutes c

namespace GroupModel

variable {G : Type*} [Group G]

instance groupAlgebraStarModule : StarModule ℂ (GroupAlgebra G) where
  star_smul c p := by
    ext g
    change star (c*p.coeff g⁻¹) = star c*star (p.coeff g⁻¹)
    exact star_mul' _ _

/-- The group trace commutes with complex scalar multiplication. -/
@[simp] theorem groupTrace_smul (c : ℂ) (p : GroupAlgebra G) : groupTrace (c • p) = c*groupTrace p := rfl

/-- The group trace as a complex-linear functional on the group algebra. -/
def groupTraceLinear : GroupAlgebra G →ₗ[ℂ] ℂ where
  toFun := groupTrace
  map_add' := groupTrace_add
  map_smul' := groupTrace_smul

/-- The group trace of an embedded complex constant is that constant. -/
@[simp] theorem groupTrace_constant (c : ℂ) : groupTrace (algebraMap ℂ (GroupAlgebra G) c) = c := by
  change groupTrace (MonoidAlgebra.single 1 c) = c
  simp

end GroupModel

end PolyCounterexample
