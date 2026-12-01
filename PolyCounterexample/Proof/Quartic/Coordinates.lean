module

public import PolyCounterexample.Proof.Quartic.Evaluation
public import PolyCounterexample.Proof.Quartic.ExactSelector
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The selfadjoint real coordinate of an element of a complex star algebra. -/
def realCoordinate (u : A) : A := (1/2 : ℂ) • (u+star u)

/-- The selfadjoint imaginary coordinate of an element of a complex star algebra. -/
def imaginaryCoordinate (u : A) : A := (-Complex.I/2 : ℂ) • (u-star u)

@[simp] theorem realCoordinate_star (u : A) : star (realCoordinate u) = realCoordinate u := by
  simp only [realCoordinate,star_smul,star_add,star_star]
  norm_num
  rw [add_comm]

@[simp] theorem imaginaryCoordinate_star (u : A) : star (imaginaryCoordinate u) = imaginaryCoordinate u := by
  simp only [imaginaryCoordinate,star_smul,star_sub,star_star]
  norm_num
  module

theorem complexCoordinate_reconstruct (u : A) :
    realCoordinate u+Complex.I • imaginaryCoordinate u = u := by
  simp only [realCoordinate,imaginaryCoordinate]
  module_nf
  norm_num [Complex.I_sq]

/-- The literal quadratic selector identity (A.4), without a normality assumption. -/
theorem selector_coordinate_identity (u s : A) :
    (realCoordinate u)^2-(7 : ℂ) • (imaginaryCoordinate u)^2+
      (4 : ℂ) • realCoordinate u-(5 : ℂ) • s =
    unitarySelector u s-(3 : ℂ) • ((1/2 : ℂ) • (star u*u+u*star u)-1) := by
  simp only [realCoordinate,imaginaryCoordinate,unitarySelector,pow_two,
    smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,sub_mul,mul_sub]
  module_nf
  norm_num [Complex.I_sq]

theorem selector_coordinate_unitary (u s : A) (hl : star u*u = 1) (hr : u*star u = 1) :
    (realCoordinate u)^2-(7 : ℂ) • (imaginaryCoordinate u)^2+
      (4 : ℂ) • realCoordinate u-(5 : ℂ) • s = unitarySelector u s := by
  rw [selector_coordinate_identity,hl,hr]
  module

/-- The 37 real/imaginary coordinates of the paper's 22-symbol dictionary. -/
def primitiveCoordinates (ds : Symbol → A) : Fin 37 → A :=
  ![realCoordinate (ds 0),imaginaryCoordinate (ds 0),realCoordinate (ds 1),imaginaryCoordinate (ds 1),
    realCoordinate (ds 2),imaginaryCoordinate (ds 2),realCoordinate (ds 3),imaginaryCoordinate (ds 3),
    realCoordinate (ds 4),imaginaryCoordinate (ds 4),realCoordinate (ds 5),imaginaryCoordinate (ds 5),
    realCoordinate (ds 6),imaginaryCoordinate (ds 6),realCoordinate (ds 7),imaginaryCoordinate (ds 7),
    realCoordinate (ds 8),imaginaryCoordinate (ds 8),realCoordinate (ds 9),imaginaryCoordinate (ds 9),
    realCoordinate (ds 10),imaginaryCoordinate (ds 10),realCoordinate (ds 11),imaginaryCoordinate (ds 11),
    realCoordinate (ds 12),imaginaryCoordinate (ds 12),realCoordinate (ds 13),imaginaryCoordinate (ds 13),
    realCoordinate (ds 14),imaginaryCoordinate (ds 14),ds 15,ds 16,ds 17,ds 18,ds 19,ds 20,ds 21]

theorem primitiveCoordinates_selfadjoint (ds : Symbol → A)
    (hds : ∀ j : Symbol, 15 ≤ j.val → star (ds j) = ds j) :
    ∀ j, star (primitiveCoordinates ds j) = primitiveCoordinates ds j := by
  intro j
  fin_cases j <;> first
    | exact realCoordinate_star _
    | exact imaginaryCoordinate_star _
    | exact hds _ (by decide)

theorem evalGaussian_complexCoordinate (xs : Fin 37 → A) (j k : Fin 37) :
    evalGaussian xs (complexCoordinate j k) = xs j+Complex.I • xs k := by
  rw [complexCoordinate,map_add,evalGaussian_smul,evalGaussian_T,evalGaussian_T]
  have hi : (imaginaryUnit : ℂ) = Complex.I := by
    simp [imaginaryUnit,GaussianInt.toComplex_def']
  rw [hi]

set_option maxHeartbeats 1000000 in
theorem primitiveCoordinates_dictionary (ds : Symbol → A) (j : Symbol) :
    evalGaussian (primitiveCoordinates ds) (dictionary j) = ds j := by
  fin_cases j
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 0 1) = ds 0
    exact (evalGaussian_complexCoordinate _ 0 1).trans (complexCoordinate_reconstruct (ds 0))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 2 3) = ds 1
    exact (evalGaussian_complexCoordinate _ 2 3).trans (complexCoordinate_reconstruct (ds 1))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 4 5) = ds 2
    exact (evalGaussian_complexCoordinate _ 4 5).trans (complexCoordinate_reconstruct (ds 2))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 6 7) = ds 3
    exact (evalGaussian_complexCoordinate _ 6 7).trans (complexCoordinate_reconstruct (ds 3))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 8 9) = ds 4
    exact (evalGaussian_complexCoordinate _ 8 9).trans (complexCoordinate_reconstruct (ds 4))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 10 11) = ds 5
    exact (evalGaussian_complexCoordinate _ 10 11).trans (complexCoordinate_reconstruct (ds 5))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 12 13) = ds 6
    exact (evalGaussian_complexCoordinate _ 12 13).trans (complexCoordinate_reconstruct (ds 6))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 14 15) = ds 7
    exact (evalGaussian_complexCoordinate _ 14 15).trans (complexCoordinate_reconstruct (ds 7))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 16 17) = ds 8
    exact (evalGaussian_complexCoordinate _ 16 17).trans (complexCoordinate_reconstruct (ds 8))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 18 19) = ds 9
    exact (evalGaussian_complexCoordinate _ 18 19).trans (complexCoordinate_reconstruct (ds 9))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 20 21) = ds 10
    exact (evalGaussian_complexCoordinate _ 20 21).trans (complexCoordinate_reconstruct (ds 10))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 22 23) = ds 11
    exact (evalGaussian_complexCoordinate _ 22 23).trans (complexCoordinate_reconstruct (ds 11))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 24 25) = ds 12
    exact (evalGaussian_complexCoordinate _ 24 25).trans (complexCoordinate_reconstruct (ds 12))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 26 27) = ds 13
    exact (evalGaussian_complexCoordinate _ 26 27).trans (complexCoordinate_reconstruct (ds 13))
  · change evalGaussian (primitiveCoordinates ds) (complexCoordinate 28 29) = ds 14
    exact (evalGaussian_complexCoordinate _ 28 29).trans (complexCoordinate_reconstruct (ds 14))
  · exact evalGaussian_T _ 30
  · exact evalGaussian_T _ 31
  · exact evalGaussian_T _ 32
  · exact evalGaussian_T _ 33
  · exact evalGaussian_T _ 34
  · exact evalGaussian_T _ 35
  · exact evalGaussian_T _ 36

end PolyCounterexample.Quartic
