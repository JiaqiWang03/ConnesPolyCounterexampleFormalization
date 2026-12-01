module

public import PolyCounterexample.Proof.Algebra.CoefficientStar
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Complex scalar multiplication satisfies the coefficient-norm bound. -/
theorem coefficientNorm_complex_smul {n : ℕ} (c : ℂ) (p : MultiPolynomial n ℂ) :
    coefficientNorm (c • p) = ‖c‖*coefficientNorm p := by
  classical
  unfold coefficientNorm
  rw [MonoidAlgebra.coeff_smul,
    Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
  simp only [Finsupp.smul_apply,Finsupp.sum,Finset.mul_sum,norm_smul]

/-- A polynomial has coefficient norm zero exactly when it is zero. -/
theorem coefficientNorm_eq_zero_iff {n : ℕ} (p : MultiPolynomial n ℂ) :
    coefficientNorm p = 0 ↔ p = 0 := by
  classical
  constructor
  · intro hp
    have he : ∀ w ∈ p.coeff.support, ‖p.coeff w‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => norm_nonneg _)).mp hp
    apply MonoidAlgebra.coeff_injective
    ext w
    by_cases hw : w ∈ p.coeff.support
    · exact norm_eq_zero.mp (he w hw)
    · simpa using Finsupp.notMem_support_iff.mp hw
  · rintro rfl
    exact coefficientNorm_zero

/-- The free polynomial algebra with its coefficient ℓ¹ norm, kept on a
separate type so no matrix or polynomial norm instance is changed. -/
def CoefficientAlgebra (n : ℕ) := MultiPolynomial n ℂ

namespace CoefficientAlgebra

variable {n : ℕ}

instance : Ring (CoefficientAlgebra n) := inferInstanceAs (Ring (MultiPolynomial n ℂ))

instance : StarRing (CoefficientAlgebra n) := inferInstanceAs (StarRing (MultiPolynomial n ℂ))

instance : Algebra ℂ (CoefficientAlgebra n) := inferInstanceAs (Algebra ℂ (MultiPolynomial n ℂ))

instance : StarModule ℂ (CoefficientAlgebra n) where
  star_smul := multiStar_smul

instance : Norm (CoefficientAlgebra n) := ⟨fun p => coefficientNorm p⟩

/-- The coefficient norm satisfies the core norm axioms. -/
theorem normCore : NormedSpace.Core ℂ (CoefficientAlgebra n) where
  norm_nonneg := coefficientNorm_nonneg
  norm_smul := coefficientNorm_complex_smul
  norm_triangle := coefficientNorm_add
  norm_eq_zero_iff := coefficientNorm_eq_zero_iff

instance : NormedAddCommGroup (CoefficientAlgebra n) := .ofCore normCore

instance : NormedRing (CoefficientAlgebra n) where
  __ : Ring (CoefficientAlgebra n) := inferInstance
  __ : NormedAddCommGroup (CoefficientAlgebra n) := inferInstance
  norm_mul_le := coefficientNorm_mul

instance : NormedAlgebra ℂ (CoefficientAlgebra n) where
  norm_smul_le c p := le_of_eq (coefficientNorm_complex_smul c p)

instance : NormOneClass (CoefficientAlgebra n) where
  norm_one := by change coefficientNorm (1 : MultiPolynomial n ℂ) = 1; simp [MonoidAlgebra.one_def]

instance : NormedStarGroup (CoefficientAlgebra n) where
  norm_star_le p := le_of_eq (coefficientNorm_star p)

/-- The canonical algebra equivalence between polynomials and the coefficient algebra. -/
def ofPolynomial : MultiPolynomial n ℂ ≃ₐ[ℂ] CoefficientAlgebra n := AlgEquiv.refl

/-- The coefficient-algebra norm agrees with the polynomial coefficient norm. -/
theorem norm_ofPolynomial (p : MultiPolynomial n ℂ) : ‖ofPolynomial p‖ = coefficientNorm p := rfl

end CoefficientAlgebra

end PolyCounterexample
