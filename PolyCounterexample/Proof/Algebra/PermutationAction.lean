module

public import PolyCounterexample.Proof.Algebra.ElementaryAction
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- Permutation matrices act on exponent columns by ξᵢ ↦ ξσ(i). -/
def permutationIntegral : Equiv.Perm Axis →* IntegralGroup :=
  (Matrix.permMatrixHom (n := Axis) (R := ℤ)).toHomUnits

/-- The integral permutation acts on Laurent exponents by permuting coordinates. -/
theorem permutation_exponent (σ : Equiv.Perm Axis) (v : Exponent) (i : Axis) :
    exponentAction (permutationIntegral σ) v i = v (σ⁻¹ i) := by
  change (((σ⁻¹).permMatrix ℤ).mulVec v) i = _
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- The embedding of axis permutations into integral matrices is injective. -/
theorem permutationIntegral_injective : Function.Injective permutationIntegral := by
  intro σ τ h
  have he (v : Exponent) (i : Axis) : v (σ⁻¹ i) = v (τ⁻¹ i) := by
    rw [← permutation_exponent σ v i, ← permutation_exponent τ v i, h]
  have hi : σ⁻¹ = τ⁻¹ := by
    apply Equiv.ext
    intro i
    by_contra hne
    have hv := he (Pi.single (σ⁻¹ i) 1) i
    simp [Pi.single, Function.update] at hv
    exact hne hv.symm
  exact inv_injective hi

/-- The additive action of an axis permutation on exponent vectors. -/
def polynomialExponentAction (σ : Equiv.Perm Axis) : (Axis → ℕ) ≃+ (Axis → ℕ) where
  toFun n i := n (σ.symm i)
  invFun n i := n (σ i)
  left_inv n := by ext; simp
  right_inv n := by ext; simp
  map_add' a b := rfl

/-- The ring automorphism induced by permuting polynomial axes. -/
def polynomialPermutation (σ : Equiv.Perm Axis) : PolynomialRing ≃+* PolynomialRing :=
  AddMonoidAlgebra.mapDomainRingEquiv (ZMod 5) (polynomialExponentAction σ)

/-- Polynomial permutation is compatible with the Laurent-polynomial embedding. -/
theorem polynomialPermutation_embedding (σ : Equiv.Perm Axis) (p : PolynomialRing) :
    polynomialEmbedding (polynomialPermutation σ p) =
      ringAction (permutationIntegral σ) (polynomialEmbedding p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp [hp,hq]
  | single n c =>
    change AddMonoidAlgebra.mapDomain exponentInclusion
      (AddMonoidAlgebra.mapDomain (polynomialExponentAction σ) (AddMonoidAlgebra.single n c)) =
      AddMonoidAlgebra.mapDomain (exponentAction (permutationIntegral σ))
        (AddMonoidAlgebra.mapDomain exponentInclusion (AddMonoidAlgebra.single n c))
    simp only [AddMonoidAlgebra.mapDomain_single]
    congr 1
    ext i
    rw [permutation_exponent]
    rfl

/-- Integral permutation matrices belong to the polynomial subgroup. -/
theorem permutation_mem_polynomial (σ : Equiv.Perm Axis) {g : LaurentGL}
    (hg : g ∈ polynomialSubgroup) : matrixAction (permutationIntegral σ) g ∈ polynomialSubgroup := by
  obtain ⟨p,hp,rfl⟩ := hg
  refine ⟨Matrix.GeneralLinearGroup.map (polynomialPermutation σ).toRingHom p,
    elementary_map _ hp, ?_⟩
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact polynomialPermutation_embedding σ (p i j)

/-- Axis permutations permute the Laurent coordinate variables. -/
theorem permutation_xi (σ : Equiv.Perm Axis) (i : Axis) :
    ringAction (permutationIntegral σ) (xi i) = xi (σ i) := by
  change ringAction (permutationIntegral σ) (monomial (signedExponent i true)) =
    monomial (signedExponent (σ i) true)
  rw [ringAction_monomial]
  congr 1
  ext j
  rw [permutation_exponent]
  simp [signedExponent, Pi.single, Function.update, ← Equiv.eq_symm_apply]

/-- Axis permutations fix the first principal root matrix. -/
theorem permutation_x (σ : Equiv.Perm Axis) : matrixAction (permutationIntegral σ) xMatrix = xMatrix := by
  change Matrix.GeneralLinearGroup.map (ringAction (permutationIntegral σ)).toRingHom (elem root12 1) = _
  rw [map_elem, map_one]
  rfl

/-- Axis permutations fix the second principal root matrix. -/
theorem permutation_y (σ : Equiv.Perm Axis) : matrixAction (permutationIntegral σ) yMatrix = yMatrix := by
  change Matrix.GeneralLinearGroup.map (ringAction (permutationIntegral σ)).toRingHom (elem root23 1) = _
  rw [map_elem, map_one]
  rfl

/-- Axis permutations permute the axis-indexed root matrices. -/
theorem permutation_z (σ : Equiv.Perm Axis) (i : Axis) :
    matrixAction (permutationIntegral σ) (zMatrix i) = zMatrix (σ i) := by
  change Matrix.GeneralLinearGroup.map (ringAction (permutationIntegral σ)).toRingHom (elem root31 (xi i)) = _
  rw [map_elem]
  change elem root31 (ringAction (permutationIntegral σ) (xi i)) = elem root31 (xi (σ i))
  rw [permutation_xi]

end PolyCounterexample.GroupModel
