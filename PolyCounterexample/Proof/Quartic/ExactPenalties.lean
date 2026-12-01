module

public import PolyCounterexample.Proof.Quartic.Coordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Evaluate a dictionary letter in an exact star-algebra dictionary. -/
def letterValue (ds : Symbol → A) (l : Letter) : A := if l.2 then star (ds l.1) else ds l.1

/-- Evaluate a one- or two-letter word in an exact star-algebra dictionary. -/
def shortValue (ds : Symbol → A) : ShortWord → A
  | .one a => letterValue ds a
  | .two a b => letterValue ds a*letterValue ds b

variable (ds : Symbol → A)
variable (hs : ∀ j : Symbol, 15 ≤ j.val → star (ds j) = ds j)
variable (hu : ∀ j : Symbol, star (ds j)*ds j = 1 ∧ ds j*star (ds j) = 1)

include hs in
theorem evalGaussian_letter (l : Letter) :
    evalGaussian (primitiveCoordinates ds) (letterPolynomial l) = letterValue ds l := by
  simp only [letterPolynomial,letterValue]
  split <;> simp only [evalGaussian_star _ (primitiveCoordinates_selfadjoint ds hs),primitiveCoordinates_dictionary]

include hs in
theorem evalGaussian_short (w : ShortWord) :
    evalGaussian (primitiveCoordinates ds) (shortPolynomial w) = shortValue ds w := by
  cases w <;> simp only [shortPolynomial,shortValue,map_mul,evalGaussian_letter ds hs]

include hu in
theorem letterValue_unitary (l : Letter) : star (letterValue ds l)*letterValue ds l = 1 := by
  unfold letterValue
  split
  · simpa only [star_star] using (hu l.1).2
  · exact (hu l.1).1

include hu in
theorem shortValue_unitary (w : ShortWord) : star (shortValue ds w)*shortValue ds w = 1 := by
  cases w with
  | one a => exact letterValue_unitary ds hu a
  | two a b =>
    simp only [shortValue,star_mul]
    calc
      star (letterValue ds b)*star (letterValue ds a)*(letterValue ds a*letterValue ds b) =
          star (letterValue ds b)*(star (letterValue ds a)*letterValue ds a)*letterValue ds b := by noncomm_ring
      _ = 1 := by rw [letterValue_unitary ds hu,mul_one,letterValue_unitary ds hu]

include hs hu in
theorem evalGaussian_norm14 (w : ShortWord) :
    evalGaussian (primitiveCoordinates ds) (norm14 w) = (14 : A) := by
  cases w <;> simp only [norm14,map_zsmul,map_mul,map_pow,map_add,
    evalGaussian_star _ (primitiveCoordinates_selfadjoint ds hs),evalGaussian_letter ds hs,
    letterValue_unitary ds hu,one_pow]
  all_goals norm_num [zsmul_eq_mul]

include hs hu in
theorem evalGaussian_majorant_zero (LR : ShortWord × ShortWord)
    (hLR : shortValue ds LR.1 = shortValue ds LR.2) :
    evalGaussian (primitiveCoordinates ds) (majorant14 LR) = 0 := by
  simp only [majorant14,map_sub,map_add,map_zsmul,map_mul,
    evalGaussian_star _ (primitiveCoordinates_selfadjoint ds hs),evalGaussian_norm14 ds hs hu,
    evalGaussian_short ds hs,hLR,shortValue_unitary ds hu]
  norm_num [zsmul_eq_mul]

include hu in
theorem evalGaussian_selector_unitary :
    evalGaussian (primitiveCoordinates ds) selectorPolynomial = unitarySelector (ds D.z) (ds D.sz) := by
  simp only [selectorPolynomial,map_sub,map_add,map_zsmul,map_pow,evalGaussian_T]
  change (realCoordinate (ds D.z))^2-(7 : ℤ) • (imaginaryCoordinate (ds D.z))^2+
    (4 : ℤ) • realCoordinate (ds D.z)-(5 : ℤ) • ds D.sz = _
  have h := selector_coordinate_unitary (ds D.z) (ds D.sz) (hu D.z).1 (hu D.z).2
  simpa only [show (7 : ℂ) = ((7 : ℤ) : ℂ) from rfl,
    show (4 : ℂ) = ((4 : ℤ) : ℂ) from rfl,
    show (5 : ℂ) = ((5 : ℤ) : ℂ) from rfl,Int.cast_smul_eq_zsmul] using h

include hs hu in
/-- All hypotheses here describe an intermediate exact dictionary; the concrete
group dictionary supplies them in the negative-witness construction. -/
theorem evalGaussian_q14_zero
    (heq : ∀ LR ∈ quadraticEquations, shortValue ds LR.1 = shortValue ds LR.2)
    (hselector : unitarySelector (ds D.z) (ds D.sz) = 0) :
    evalGaussian (primitiveCoordinates ds) q14 = 0 := by
  have hbin : evalGaussian (primitiveCoordinates ds) (quadraticEquations.map majorant14).sum = 0 := by
    rw [map_list_sum]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨LR,hLR,rfl⟩ := List.mem_map.mp ha
    obtain ⟨LR',hLR',rfl⟩ := List.mem_map.mp hLR
    exact evalGaussian_majorant_zero ds hs hu LR' (heq LR' hLR')
  have hunit : evalGaussian (primitiveCoordinates ds)
      (penalizedSymbols.map (fun u => (1-star (dictionary u)*dictionary u)^2)).sum = 0 := by
    rw [map_list_sum]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    simp only [map_pow,map_sub,map_one,map_mul,
      evalGaussian_star _ (primitiveCoordinates_selfadjoint ds hs),primitiveCoordinates_dictionary,(hu u).1]
    simp
  have hsz : ds D.sz^2 = 1 := by
    simpa only [pow_two,hs D.sz (by decide)] using (hu D.sz).1
  simp only [q14,map_add,map_zsmul,map_pow,map_sub,map_one,hbin,hunit,
    evalGaussian_selector_unitary ds hu,hselector,primitiveCoordinates_dictionary,hsz]
  simp

end PolyCounterexample.Quartic
