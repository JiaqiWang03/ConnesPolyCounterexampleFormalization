module

public import PolyCounterexample.Spec.GroupBase
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The inclusion of exponent vectors is injective. -/
theorem exponentInclusion_injective : Function.Injective exponentInclusion := by
  intro a b h
  ext i
  have hi : (a i : ℤ) = b i := congrFun h i
  exact_mod_cast hi

/-- The polynomial embedding into Laurent matrices is injective. -/
theorem polynomialEmbedding_injective : Function.Injective polynomialEmbedding :=
  AddMonoidAlgebra.mapDomain_injective exponentInclusion_injective

/-- The general-linear representation of polynomial matrices is injective. -/
theorem polynomialGLMap_injective :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Axis) polynomialEmbedding) := by
  intro g h he
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply polynomialEmbedding_injective
  exact congrArg (fun m : LaurentGL => m i j) he

/-- The subgroup used in the amalgam is a faithful copy of the polynomial elementary group. -/
def polynomialGroupEquiv : PolynomialEL ≃* polynomialSubgroup :=
  PolynomialEL.equivMapOfInjective (Matrix.GeneralLinearGroup.map polynomialEmbedding)
    polynomialGLMap_injective

/-- Every elementary root matrix belongs to the elementary subgroup. -/
theorem elem_mem_elementary {R : Type*} [CommRing R] (r : Root) (c : R) :
    elem r c ∈ elementarySubgroup R := Subgroup.subset_closure ⟨r,c,rfl⟩

/-- The canonical map on elementary matrices agrees with matrix evaluation. -/
theorem elementary_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {g : Matrix.GeneralLinearGroup Axis R} (hg : g ∈ elementarySubgroup R) :
    Matrix.GeneralLinearGroup.map f g ∈ elementarySubgroup S := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨r,c,rfl⟩ := hg
    rw [map_elem]
    exact elem_mem_elementary r (f c)
  | one => simpa only [map_one] using (elementarySubgroup S).one_mem
  | mul x y _ _ hx hy => simpa only [map_mul] using (elementarySubgroup S).mul_mem hx hy
  | inv x _ hx => simpa only [map_inv] using (elementarySubgroup S).inv_mem hx

/-- The polynomial subgroup is contained in the elementary subgroup. -/
theorem polynomialSubgroup_le : polynomialSubgroup ≤ LaurentEL := by
  rintro _ ⟨g,hg,rfl⟩
  exact elementary_map polynomialEmbedding hg

/-- Root elementary matrices belong to the polynomial subgroup. -/
theorem elem_polynomial_mem (r : Root) (c : PolynomialRing) :
    elem r (polynomialEmbedding c) ∈ polynomialSubgroup :=
  ⟨elem r c, elem_mem_elementary r c, map_elem polynomialEmbedding r c⟩

/-- Each Laurent coordinate belongs to the polynomial model. -/
theorem xi_polynomial (i : Axis) :
    polynomialEmbedding (AddMonoidAlgebra.single (Pi.single i 1) 1) = xi i := by
  change AddMonoidAlgebra.mapDomain exponentInclusion (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext j
  by_cases h : i = j <;> simp [exponentInclusion, coefficientExponent, signedExponent, h]

/-- The first principal root matrix belongs to the polynomial subgroup. -/
theorem xMatrix_mem : xMatrix ∈ polynomialSubgroup := by
  simpa only [map_one, xMatrix] using elem_polynomial_mem root12 1

/-- The second principal root matrix belongs to the polynomial subgroup. -/
theorem yMatrix_mem : yMatrix ∈ polynomialSubgroup := by
  simpa only [map_one, yMatrix] using elem_polynomial_mem root23 1

/-- Every axis root matrix belongs to the polynomial subgroup. -/
theorem zMatrix_mem (i : Axis) : zMatrix i ∈ polynomialSubgroup := by
  rw [zMatrix, ← xi_polynomial]
  exact elem_polynomial_mem root31 _

/-- Polynomial subgroup matrices have the stated zero-coefficient property. -/
theorem polynomial_coeff_zero {v : Exponent} (hv : ∃ i, v i < 0) (p : PolynomialRing) :
    (polynomialEmbedding p).coeff v = 0 := by
  change Finsupp.mapDomain exponentInclusion p.coeff v = 0
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨n,hn⟩
  obtain ⟨i,hi⟩ := hv
  have he : (n i : ℤ) = v i := congrFun hn i
  have hp := Int.natCast_nonneg (n i)
  omega

/-- The backward exponent has the stated first coordinate. -/
theorem backwardExponent_first : backwardExponent 0 = -1 := by
  simp [backwardExponent, signedExponent]

/-- The inverse-conjugated root has a negative Laurent exponent, so is outside H. -/
theorem backwardMatrix_not_mem : backwardMatrix ∉ polynomialSubgroup := by
  rintro ⟨g,hg,he⟩
  have hc := polynomial_coeff_zero (v := backwardExponent) ⟨0, by rw [backwardExponent_first]; norm_num⟩
    (g 2 0)
  have he' : polynomialEmbedding (g 2 0) = monomial backwardExponent := by
    have h := congrArg (fun m : LaurentGL => m 2 0) he
    simpa [backwardMatrix, elem, Matrix.transvection, root31, source, target] using h
  rw [he'] at hc
  have hone : (1 : ZMod 5) = 0 := by simpa [monomial] using hc
  exact (by decide : (1 : ZMod 5) ≠ 0) hone

/-- The concrete inverse shear produces exactly the forbidden Laurent monomial. -/
theorem inverse_shear_z2 :
    matrixAction (integralShear root12)⁻¹ (zMatrix 1) = backwardMatrix := by
  change Matrix.GeneralLinearGroup.map (ringAction (integralShear root12)⁻¹).toRingHom
    (elem root31 (xi 1)) = _
  rw [map_elem]
  congr 1
  change ringAction (integralShear root12)⁻¹ (coefficient (some (1,true))) = _
  have h : ringAction (integralShear root12)⁻¹ (coefficient (some (1,true))) =
      coefficient (some (1,true)) * coefficient (some (0,false)) := by
    simpa [root12, source, target, signMul] using shear_coefficient root12 false true 1
  rw [h]
  change monomial (signedExponent 1 true) * monomial (signedExponent 0 false) = _
  exact (monomial_add _ _).symm

end PolyCounterexample.GroupModel
