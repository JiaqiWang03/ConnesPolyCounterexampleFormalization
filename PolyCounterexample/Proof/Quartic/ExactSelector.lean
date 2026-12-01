module

public import PolyCounterexample.Spec.QuarticSelector
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem fifthSum_square {g : A} (hg : g^5 = 1) :
    fifthSum g*fifthSum g = (5 : ℂ) • fifthSum g := by
  calc
    fifthSum g*fifthSum g = 5*fifthSum g+(g^5-1)*(g^3+2*g^2+3*g+4) := by
      unfold fifthSum
      noncomm_ring
    _ = (5 : ℂ) • fifthSum g := by
      rw [hg]
      simp only [sub_self,zero_mul,add_zero,Algebra.smul_def]
      congr 1
      exact (map_ofNat (algebraMap ℂ A) 5).symm

theorem star_eq_fourth {g : A} (hu : star g*g = 1) (hg : g^5 = 1) : star g = g^4 := by
  calc
    star g = star g*1 := (mul_one _).symm
    _ = star g*(g*g^4) := by rw [← pow_succ',hg]
    _ = g^4 := by rw [← mul_assoc,hu,one_mul]

theorem fifthSum_star {g : A} (hu : star g*g = 1) (hg : g^5 = 1) :
    star (fifthSum g) = fifthSum g := by
  have h8 : g^8 = g^3 := pow_eq_pow_of_modEq (n := 5) (by decide) hg
  have h12 : g^12 = g^2 := pow_eq_pow_of_modEq (n := 5) (by decide) hg
  have h16 : g^16 = g := by simpa using pow_eq_pow_of_modEq (x := g) (n := 5) (a := 16) (b := 1) (by decide) hg
  simp only [fifthSum,star_add,star_one,star_pow,star_eq_fourth hu hg,← pow_mul]
  norm_num only at *
  rw [h8,h12,h16]
  abel

theorem fifthSymmetry_star {g : A} (hu : star g*g = 1) (hg : g^5 = 1) :
    star (fifthSymmetry g) = fifthSymmetry g := by
  simp only [fifthSymmetry,star_sub,star_smul,star_one,fifthSum_star hu hg]
  norm_num

theorem fifthSymmetry_square {g : A} (hg : g^5 = 1) : (fifthSymmetry g)^2 = 1 := by
  have he : ((2/5 : ℂ) • fifthSum g-1)^2 =
      (4/25 : ℂ) • (fifthSum g*fifthSum g)-(4/5 : ℂ) • fifthSum g+1 := by
    simp only [pow_two,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
      smul_smul,mul_one,one_mul]
    module
  rw [fifthSymmetry,he,fifthSum_square hg,smul_smul]
  module

/-- The exact-order clause of Lemma A.2, in every complex star algebra. -/
theorem fifthSymmetry_selector {g : A} (hu : star g*g = 1) (hg : g^5 = 1) :
    unitarySelector g (fifthSymmetry g) = 0 := by
  have h8 : g^8 = g^3 := pow_eq_pow_of_modEq (n := 5) (by decide) hg
  simp only [unitarySelector,fifthSymmetry,star_eq_fourth hu hg,← pow_mul]
  norm_num only
  rw [h8]
  unfold fifthSum
  module

end PolyCounterexample.Quartic
