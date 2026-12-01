module

public import PolyCounterexample.Proof.Algebra.InverseTranspose
public import PolyCounterexample.Proof.Algebra.PolynomialSubgroup
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix

/-- The root reflected by `theta`. -/
def reflectedRoot (r : Root) : Root :=
  ⟨(Fin.rev (target r), Fin.rev (source r)), fun h => r.property (Fin.rev_injective h).symm⟩

/-- The coefficient transformation associated with reflection at a root. -/
def reflectedCoefficient {R : Type*} [CommRing R] (r : Root) (c : R) : R :=
  if source r = 1 ∨ target r = 1 then c else -c

/-- The antidiagonal inverse transpose sends every elementary generator to an elementary
generator. -/
theorem theta_elem {R : Type*} [CommRing R] (r : Root) (c : R) :
    theta R (elem r c) = elem (reflectedRoot r) (reflectedCoefficient r c) := by
  rw [theta_apply, inverseTranspose_elem, signJ_inv]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rcases r with ⟨⟨a,b⟩,hab⟩
  fin_cases a <;> fin_cases b <;> try contradiction
  all_goals
    fin_cases i <;> fin_cases j <;>
      simp [signJ, coe_elem, reflectedRoot, reflectedCoefficient, reverse, source, target,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.rev]

/-- The reflection preserves the elementary Laurent subgroup. -/
theorem theta_mem_elementary {R : Type*} [CommRing R] {g : Matrix.GeneralLinearGroup Axis R}
    (hg : g ∈ elementarySubgroup R) : theta R g ∈ elementarySubgroup R := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨r,c,rfl⟩ := hg
    rw [theta_elem]
    exact elem_mem_elementary _ _
  | one => simpa only [map_one] using (elementarySubgroup R).one_mem
  | mul g h _ _ hg hh => simpa only [map_mul] using (elementarySubgroup R).mul_mem hg hh
  | inv g _ hg => simpa only [map_inv] using (elementarySubgroup R).inv_mem hg

/-- The reflection maps an elementary matrix to the reflected root and coefficient. -/
theorem theta_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix.GeneralLinearGroup Axis R) :
    Matrix.GeneralLinearGroup.map f (theta R g) = theta S (Matrix.GeneralLinearGroup.map f g) := by
  rw [theta_apply, theta_apply, map_mul, map_mul, map_inv]
  have hs : Matrix.GeneralLinearGroup.map f (signJ R) = signJ S := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [signJ, Matrix.GeneralLinearGroup.map]
  have ht : Matrix.GeneralLinearGroup.map f (inverseTranspose R g) =
      inverseTranspose S (Matrix.GeneralLinearGroup.map f g) := by
    apply Units.ext
    rfl
  rw [hs, ht]

/-- The reflection preserves membership in the polynomial subgroup. -/
theorem theta_mem_polynomial {g : LaurentGL} (hg : g ∈ polynomialSubgroup) :
    theta Laurent g ∈ polynomialSubgroup := by
  obtain ⟨p,hp,rfl⟩ := hg
  exact ⟨theta PolynomialRing p, theta_mem_elementary hp, theta_map polynomialEmbedding p⟩

end PolyCounterexample.GroupModel
