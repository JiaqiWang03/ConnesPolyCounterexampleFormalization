module

public import PolyCounterexample.Proof.Algebra.CoefficientNormedAlgebra
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open UniformSpace

/-- Absolutely summable noncommutative series, as the coefficient-norm completion. -/
abbrev CoefficientCompletion (n : ℕ) := Completion (CoefficientAlgebra n)

namespace CoefficientCompletion

variable {n : ℕ}

instance : NormedAlgebra ℂ (CoefficientCompletion n) where
  norm_smul_le := norm_smul_le

/-- The continuous star operation induced on the coefficient completion. -/
def adjoint : CoefficientCompletion n →L⋆[ℂ] CoefficientCompletion n :=
  (starL ℂ (A := CoefficientAlgebra n)).toContinuousLinearMap.completion

instance : Star (CoefficientCompletion n) := ⟨adjoint⟩

/-- The completed star agrees with the coefficient-algebra star on embedded elements. -/
@[simp] theorem star_coe (p : CoefficientAlgebra n) :
    star (p : CoefficientCompletion n) = (star p : CoefficientAlgebra n) :=
  ContinuousLinearMap.completion_apply_coe _ _

instance : ContinuousStar (CoefficientCompletion n) := ⟨adjoint.continuous⟩

instance : StarRing (CoefficientCompletion n) where
  star_involutive p := by
    induction p using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_star.comp continuous_star) continuous_id
    | ih p => simp
  star_add p q := adjoint.map_add p q
  star_mul p q := by
    induction p,q using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih p q => simp only [← Completion.coe_mul,star_coe,star_mul]

instance : StarModule ℂ (CoefficientCompletion n) where
  star_smul c p := adjoint.map_smulₛₗ c p

instance : NormedStarGroup (CoefficientCompletion n) where
  norm_star_le p := by
    induction p using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih p => simp only [star_coe,Completion.norm_coe,norm_star,le_refl]

/-- The canonical algebra map from polynomials to the coefficient completion. -/
def ofPolynomial : MultiPolynomial n ℂ →ₐ[ℂ] CoefficientCompletion n where
  __ := (Completion.coeRingHom : CoefficientAlgebra n →+* CoefficientCompletion n).comp
    CoefficientAlgebra.ofPolynomial.toRingHom
  commutes' c := rfl

/-- The canonical polynomial embedding commutes with the star operation. -/
@[simp] theorem ofPolynomial_star (p : MultiPolynomial n ℂ) : ofPolynomial (star p) = star (ofPolynomial p) :=
  (star_coe (CoefficientAlgebra.ofPolynomial p)).symm

/-- The completion norm of a polynomial equals its coefficient norm. -/
theorem norm_ofPolynomial (p : MultiPolynomial n ℂ) : ‖ofPolynomial p‖ = coefficientNorm p :=
  Completion.norm_coe _

end CoefficientCompletion

end PolyCounterexample
