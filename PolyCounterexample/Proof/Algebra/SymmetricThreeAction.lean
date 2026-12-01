module

public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The transposition exchanging the first two symmetric-group coordinates. -/
def firstSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The transposition exchanging the first and third symmetric-group coordinates. -/
def secondSwap : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Computes the symmetric three-element action in all generator cases. -/
theorem symmetricThree_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = firstSwap ∨ σ = secondSwap ∨ σ = firstSwap*secondSwap ∨
      σ = secondSwap*firstSwap ∨ σ = firstSwap*secondSwap*firstSwap := by
  revert σ
  decide +kernel

/-- The symmetric action on a pair of group elements. -/
def symmetricThreeValue {K : Type*} [Group K] (a b : K) (σ : Equiv.Perm (Fin 3)) : K :=
  if σ = 1 then 1 else if σ = firstSwap then a else if σ = secondSwap then b else
  if σ = firstSwap*secondSwap then a*b else if σ = secondSwap*firstSwap then b*a else a*b*a

/-- The Coxeter relations for two transpositions define an action of the actual permutation group
S₃. -/
def symmetricThreeHom {K : Type*} [Group K] (a b : K)
    (ha : a*a = 1) (hb : b*b = 1) (hab : (a*b)^3 = 1) : Equiv.Perm (Fin 3) →* K where
  toFun := symmetricThreeValue a b
  map_one' := by simp [symmetricThreeValue]
  map_mul' σ τ := by
    have hai : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha).symm
    have hbi : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb).symm
    have hprod : (a*b*a)*(b*a*b) = 1 := by
      calc
        _ = (a*b)^3 := by simp only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc]
        _ = 1 := hab
    have hbraid : a*b*a = b*a*b := by
      have h := mul_eq_one_iff_eq_inv.mp hprod
      simpa only [mul_inv_rev, hai, hbi, mul_assoc] using h
    have hcancel_a (x : K) : x*a*a = x := by rw [mul_assoc, ha, mul_one]
    have hcancel_b (x : K) : x*b*b = x := by rw [mul_assoc, hb, mul_one]
    have habab : a*b*a*b = b*a := by rw [hbraid, hcancel_b]
    rcases symmetricThree_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases symmetricThree_cases τ with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp +decide only [symmetricThreeValue, ite_true, ite_false, ← mul_assoc, one_mul, mul_one,
        ha, hb, hcancel_a, hcancel_b, ← hbraid, habab]

/-- The symmetric action maps the first transposition to the first supplied involution. -/
theorem symmetricThreeHom_first {K : Type*} [Group K] (a b : K)
    (ha : a*a = 1) (hb : b*b = 1) (hab : (a*b)^3 = 1) :
    symmetricThreeHom a b ha hb hab firstSwap = a := by
  change symmetricThreeValue a b firstSwap = a
  simp +decide only [symmetricThreeValue, ite_true, ite_false]

/-- The symmetric action maps the second transposition to the second supplied involution. -/
theorem symmetricThreeHom_second {K : Type*} [Group K] (a b : K)
    (ha : a*a = 1) (hb : b*b = 1) (hab : (a*b)^3 = 1) :
    symmetricThreeHom a b ha hb hab secondSwap = b := by
  change symmetricThreeValue a b secondSwap = b
  simp +decide only [symmetricThreeValue, ite_true, ite_false]

end PolyCounterexample.GroupModel
