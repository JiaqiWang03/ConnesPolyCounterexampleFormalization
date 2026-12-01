module

public import PolyCounterexample.Proof.Rigidity.RetainedFullRecovery
public import PolyCounterexample.Proof.Algebra.InvolutionReduction
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 1200000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis

/-- An involutory unitary tuple is entrywise self-adjoint. -/
theorem symmetry_unitary_star {d : ℕ} (S : Fin 6 → UnitaryMatrix d) (hS : ∀ j, S j*S j = 1) :
    ∀ j, star (S j) = S j :=
  fun j ↦ (eq_inv_of_mul_eq_one_left (hS j)).symm

/-- The fixed literal relators evaluate to the intermediate unitary dictionary. -/
theorem literal_retained_dictionary {d : ℕ} (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (i : Fin 15) :
    FreeMonoid.lift S (retainedRelator i) =
      UnitaryReadout.retained (S 0) (S 1*S 2) (S 3*S 5) (S 4*S 5) (S 5) i := by
  let a := S 1*S 2
  let t := S 3*S 5
  let z := S 4*S 5
  let x := S 0*z*S 0
  have hstar := symmetry_unitary_star S hS
  have hx1 : FreeMonoid.lift S X1 = S 0 := by
    change FreeMonoid.lift S (FreeMonoid.of (0 : Fin 6)) = _
    simp
  have hx2 : FreeMonoid.lift S X2 = S 1 := by
    change FreeMonoid.lift S (FreeMonoid.of (1 : Fin 6)) = _
    simp
  have hx3 : FreeMonoid.lift S X3 = S 2 := by
    change FreeMonoid.lift S (FreeMonoid.of (2 : Fin 6)) = _
    simp
  have hx4 : FreeMonoid.lift S X4 = S 3 := by
    change FreeMonoid.lift S (FreeMonoid.of (3 : Fin 6)) = _
    simp
  have hx5 : FreeMonoid.lift S X5 = S 4 := by
    change FreeMonoid.lift S (FreeMonoid.of (4 : Fin 6)) = _
    simp
  have hx6 : FreeMonoid.lift S X6 = S 5 := by
    change FreeMonoid.lift S (FreeMonoid.of (5 : Fin 6)) = _
    simp
  have hs : FreeMonoid.lift S Readout.s = S 0 := hx1
  have hq : FreeMonoid.lift S Readout.q = S 5 := hx6
  have ha : FreeMonoid.lift S Readout.a = a := by simp [Readout.a, hx2, hx3, a]
  have ht : FreeMonoid.lift S Readout.t = t := by simp [Readout.t, hx4, hx6, t]
  have hz : FreeMonoid.lift S Readout.z = z := by simp [Readout.z, hx5, hx6, z]
  have hxx : FreeMonoid.lift S Readout.x = x := by simp [Readout.x, hs, hz, x]
  have hr : FreeMonoid.lift S Readout.r = UnitaryReadout.r t := by simp [Readout.r, ht, UnitaryReadout.r]
  have hv : FreeMonoid.lift S Readout.v = UnitaryReadout.v t := by simp [Readout.v, ht, UnitaryReadout.v]
  have hz2 : FreeMonoid.lift S Readout.z2 = UnitaryReadout.z2 t z := by
    simp only [Readout.z2, map_mul, eval_word_star S hstar, hr, hz, Unitary.star_eq_inv]
    rfl
  have hz3 : FreeMonoid.lift S Readout.z3 = UnitaryReadout.z3 t z := by
    simp only [Readout.z3, map_mul, eval_word_star S hstar, hr, hz, Unitary.star_eq_inv]
    rfl
  have hap : FreeMonoid.lift S Readout.aPlus = UnitaryReadout.aPlus a t := by
    simp only [Readout.aPlus, map_mul, eval_word_star S hstar, hr, ha, Unitary.star_eq_inv]
    rfl
  have hb : FreeMonoid.lift S Readout.b = UnitaryReadout.b a (S 5) := by
    simp only [Readout.b, map_mul, hq, ha]
    rfl
  have hd : FreeMonoid.lift S Readout.d = UnitaryReadout.d x z := by
    simp only [Readout.d, Readout.commutator, map_mul, eval_word_star S hstar, hxx, hz, Unitary.star_eq_inv]
    rfl
  have hell : FreeMonoid.lift S Readout.ell = UnitaryReadout.ell t (S 5) := by
    simp only [Readout.ell, map_mul, hr, hq]
    rfl
  have he : FreeMonoid.lift S Readout.e2 = UnitaryReadout.eTemporary x t z (S 5) := by
    simp only [Readout.e2, map_mul, eval_word_star S hstar, hell, hd, Unitary.star_eq_inv]
    rfl
  have hp : FreeMonoid.lift S Readout.p = UnitaryReadout.p x t z (S 5) := by
    simp only [Readout.p, map_mul, eval_word_star S hstar, hd, he, Unitary.star_eq_inv]
    rfl
  change FreeMonoid.lift S (retainedRelator i) = UnitaryReadout.retained (S 0) a t z (S 5) i
  fin_cases i <;>
    simp [retainedRelator, Readout.relators, Readout.commutator, UnitaryReadout.retained,
      eval_word_star S hstar, hs, hq, ha, ht, hz, hxx, hv, hz2, hz3, hap, hb, hd, hp,
      Unitary.star_eq_inv, unitaryGroupCommutator, x]

/-- Retained dictionary defects equal the corresponding literal penalty defects. -/
theorem literal_retained_defect {d : ℕ} (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (i : Fin 15) :
    unitaryLength (UnitaryReadout.retained (S 0) (S 1*S 2) (S 3*S 5) (S 4*S 5) (S 5) i) =
      unitaryLength (FreeMonoid.lift S (retainedPenalty i)) := by
  rw [← literal_retained_dictionary S hS i,
    eval_retained_conjugate S hS (symmetry_unitary_star S hS) i]
  exact unitaryLength_conj _ _

/-- Literal polynomial penalties recover all 98 tests after finite-order correction. -/
theorem full_defects98_of_literal_penalties {d : ℕ} [NeZero d] (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (h6 : (S 3*S 5)^6 = 1) (h3 : (S 5*S 0)^3 = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : Fin 15, unitaryLength (FreeMonoid.lift S (retainedPenalty i)) ≤ ε) :
    FullRelations.Defects98
      (UnitaryReadout.full (S 0*(S 4*S 5)*S 0) (S 1*S 2) (S 3*S 5) (S 4*S 5) (S 5))
      (3*(2:ℝ)^13*ε) := by
  have hi (j : Fin 6) : (S j)⁻¹ = S j := (eq_inv_of_mul_eq_one_left (hS j)).symm
  have hqt : S 5*(S 3*S 5)*S 5 = (S 3*S 5)⁻¹ := by
    simp only [mul_inv_rev, hi, mul_assoc, hS 5, mul_one]
  have hqz : S 5*(S 4*S 5)*S 5 = (S 4*S 5)⁻¹ := by
    simp only [mul_inv_rev, hi, mul_assoc, hS 5, mul_one]
  exact (retained_full_recovery98 d (S 0) (S 1*S 2) (S 3*S 5) (S 4*S 5) (S 5) ε
    (hS 0) (hS 5) hqt hqz h6 h3 hε (fun i ↦ by rw [literal_retained_defect S hS]; exact h i)).1

/-- Literal polynomial penalties recover all 97 tests after finite-order correction. -/
theorem full_defects_of_literal_penalties {d : ℕ} [NeZero d] (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) (h6 : (S 3*S 5)^6 = 1) (h3 : (S 5*S 0)^3 = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i : Fin 15, unitaryLength (FreeMonoid.lift S (retainedPenalty i)) ≤ ε) :
    FullRelations.Defects
      (UnitaryReadout.full (S 0*(S 4*S 5)*S 0) (S 1*S 2) (S 3*S 5) (S 4*S 5) (S 5))
      (3*(2:ℝ)^13*ε) :=
  (FullRelations.defects98_iff.mp (full_defects98_of_literal_penalties S hS h6 h3 hε h)).1

end PolyCounterexample.Rigidity
