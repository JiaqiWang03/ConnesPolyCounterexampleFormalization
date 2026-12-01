module

public import PolyCounterexample.Spec.QuarticSelector
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A]

/-- The Gram distance from an element to the identity used by the selector certificates. -/
def selectorDistance (g : A) : A := star (g-1)*(g-1)

/-- The Hermitian average controlling the fifth-power selector. -/
def selectorAverage (g : A) : A := 1+g+star g+g^2+(star g)^2

theorem selectorDistance_star (g : A) : star (selectorDistance g) = selectorDistance g := by
  simp only [selectorDistance,star_mul,star_star]

theorem selectorAverage_star (g : A) : star (selectorAverage g) = selectorAverage g := by
  simp only [selectorAverage,star_add,star_one,star_pow,star_star]
  abel

variable (g : A) (hl : star g*g = 1) (hr : g*star g = 1)

include hl in
theorem selectorDistance_eq : selectorDistance g = 2-g-star g := by
  simp only [selectorDistance,star_sub,star_one,sub_mul,mul_sub,mul_one,one_mul,hl]
  noncomm_ring <;> norm_num <;> abel

include hl hr in
theorem selectorAverage_polynomial :
    selectorAverage g = (selectorDistance g)^2-5*selectorDistance g+5 := by
  rw [selectorDistance_eq g hl]
  unfold selectorAverage
  noncomm_ring [hl,hr]
  norm_num
  abel_nf
  norm_num
  abel

include hl in
theorem selectorPlus_gram : star (g+1)*(g+1) = 4-selectorDistance g := by
  rw [selectorDistance_eq g hl]
  simp only [star_add,star_one,add_mul,mul_add,mul_one,one_mul,hl]
  noncomm_ring <;> norm_num <;> abel

include hr in
theorem fifth_selector_factor : g^5-1 = g^2*(g-1)*selectorAverage g := by
  have hc (x : A) : g*(star g*x) = x := by rw [← mul_assoc,hr,one_mul]
  unfold selectorAverage
  noncomm_ring [hr,hc] <;> norm_num <;> abel

include hl hr in
theorem fifth_selector_gram :
    star (g^5-1)*(g^5-1) = selectorDistance g*(selectorAverage g)^2 := by
  have hc (x : A) : star g*(g*x) = x := by rw [← mul_assoc,hl,one_mul]
  rw [fifth_selector_factor g hr]
  have he : star (g^2*(g-1)*selectorAverage g)*(g^2*(g-1)*selectorAverage g) =
      selectorAverage g*selectorDistance g*selectorAverage g := by
    simp only [star_mul,selectorAverage_star,star_pow]
    unfold selectorDistance
    noncomm_ring [hl,hc] <;> norm_num <;> abel
  rw [he,selectorAverage_polynomial g hl hr]
  noncomm_ring <;> norm_num <;> abel

include hl hr in
/-- The first spectral comparison of A.2 is an explicit Hermitian square. -/
theorem selector_first_square :
    4*(selectorAverage g)^2-star (g^5-1)*(g^5-1) =
      star ((g+1)*selectorAverage g)*((g+1)*selectorAverage g) := by
  have he : star ((g+1)*selectorAverage g)*((g+1)*selectorAverage g) =
      selectorAverage g*(star (g+1)*(g+1))*selectorAverage g := by
    rw [star_mul,selectorAverage_star]
    simp only [mul_assoc]
  rw [he,selectorPlus_gram g hl,fifth_selector_gram g hl hr,selectorAverage_polynomial g hl hr]
  noncomm_ring <;> norm_num <;> abel

include hl hr in
/-- An explicit three-square certificate replaces the functional-calculus
comparison in A.2; it is valid in every complex star algebra. -/
theorem selector_second_squares :
    5*(5-selectorAverage g)-star (g^5-1)*(g^5-1) =
      star ((g+1)*selectorDistance g*(3-selectorDistance g))*
        ((g+1)*selectorDistance g*(3-selectorDistance g))+
      2*(star ((g+1)*selectorDistance g)*((g+1)*selectorDistance g))+
      star (selectorDistance g)*selectorDistance g := by
  have h3 : star (3-selectorDistance g) = 3-selectorDistance g := by
    rw [star_sub,star_ofNat,selectorDistance_star]
  have he1 : star ((g+1)*selectorDistance g*(3-selectorDistance g))*
      ((g+1)*selectorDistance g*(3-selectorDistance g)) =
      (3-selectorDistance g)*selectorDistance g*(star (g+1)*(g+1))*
        selectorDistance g*(3-selectorDistance g) := by
    simp only [star_mul,h3,selectorDistance_star,mul_assoc]
  have he2 : star ((g+1)*selectorDistance g)*((g+1)*selectorDistance g) =
      selectorDistance g*(star (g+1)*(g+1))*selectorDistance g := by
    simp only [star_mul,selectorDistance_star,mul_assoc]
  rw [he1,he2,selectorDistance_star,selectorPlus_gram g hl,
    fifth_selector_gram g hl hr,selectorAverage_polynomial g hl hr]
  noncomm_ring <;> norm_num <;> abel

end PolyCounterexample.Quartic
