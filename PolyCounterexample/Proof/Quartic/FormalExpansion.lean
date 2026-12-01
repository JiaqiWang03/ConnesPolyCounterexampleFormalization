module

public import PolyCounterexample.Spec.FormalQuartic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

theorem gaussian_polynomial_star_smul (c : GaussianInt) (p : Polynomial37) :
    star (c • p) = star c • star p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add,star_add,hp,hq]
  | single w b =>
    change multiAdjoint (c • MonoidAlgebra.single w b) = star c • multiAdjoint (MonoidAlgebra.single w b)
    simp only [MonoidAlgebra.smul_single,multiAdjoint_single,smul_eq_mul,star_mul,mul_comm]

theorem formalPrimitiveCoordinates_index (l : Letter) :
    formalPrimitiveCoordinates (formalIndex l) = letterPolynomial l := by
  obtain ⟨u,b⟩ := l
  fin_cases u <;> cases b <;>
    simp [formalPrimitiveCoordinates,formalIndex,letterPolynomial,dictionary,T]

@[simp] theorem formal_expansion_letter (l : Letter) :
    formalPrimitiveExpansion (formalLetter l) = letterPolynomial l := by
  simp only [formalPrimitiveExpansion,formalLetter,multiVariable,multiEval,
    MonoidAlgebra.lift_single,FreeMonoid.lift_eval_of,one_smul]
  exact formalPrimitiveCoordinates_index l

@[simp] theorem oppositeLetter_polynomial (l : Letter) :
    letterPolynomial (oppositeLetter l) = star (letterPolynomial l) := by
  obtain ⟨u,b⟩ := l
  cases b <;> simp [oppositeLetter,letterPolynomial]

@[simp] theorem formal_expansion_short (w : ShortWord) :
    formalPrimitiveExpansion (formalShort w) = shortPolynomial w := by
  cases w <;> simp only [formalShort,shortPolynomial,map_mul,formal_expansion_letter]

@[simp] theorem formal_expansion_shortAdj (w : ShortWord) :
    formalPrimitiveExpansion (formalShortAdj w) = star (shortPolynomial w) := by
  cases w <;> simp only [formalShortAdj,shortPolynomial,map_mul,
    formal_expansion_letter,oppositeLetter_polynomial,star_mul]

@[simp] theorem formal_expansion_norm (w : ShortWord) :
    formalPrimitiveExpansion (formalNorm28 w) = (2:ℤ) • norm14 w := by
  cases w <;> simp only [formalNorm28,norm14,map_zsmul,map_add,map_mul,map_pow,
    formal_expansion_letter,oppositeLetter_polynomial,smul_smul] <;> norm_num

@[simp] theorem formal_expansion_majorant (LR : ShortWord × ShortWord) :
    formalPrimitiveExpansion (formalMajorant28 LR) = (2:ℤ) • majorant14 LR := by
  simp only [formalMajorant28,majorant14,map_sub,map_add,map_zsmul,map_mul,
    formal_expansion_norm,formal_expansion_shortAdj,formal_expansion_short,
    smul_sub,smul_add,smul_smul]
  norm_num

theorem formal_expansion_selector :
    formalPrimitiveExpansion formalSelector2 = (2:ℤ) • selectorPolynomial := by
  have hI : star imaginaryUnit = -imaginaryUnit := by decide
  have hI2 : imaginaryUnit*imaginaryUnit = (-1:GaussianInt) := by decide
  simp only [formalSelector2,map_sub,map_add,map_zsmul,map_mul,map_pow,formal_expansion_letter,
    plain,dagger,letterPolynomial,Bool.false_eq_true,ite_true,ite_false]
  change (4:ℤ) • (complexCoordinate 2 3)^2+(4:ℤ) • (star (complexCoordinate 2 3))^2+
    (4:ℤ) • complexCoordinate 2 3+(4:ℤ) • star (complexCoordinate 2 3)-
    (3:ℤ) • (star (complexCoordinate 2 3)*complexCoordinate 2 3+
      complexCoordinate 2 3*star (complexCoordinate 2 3))-(10:ℤ) • T 34 = _
  simp only [complexCoordinate,star_add,gaussian_polynomial_star_smul,hI,T,star_multiVariable,neg_smul,
    selectorPolynomial,pow_two,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,
    mul_smul_comm,smul_add,smul_neg,neg_mul,mul_neg,neg_neg,smul_smul,hI2,neg_one_smul]
  module

theorem formal_expansion_q28 : formalPrimitiveExpansion formalQ28 = (2:ℤ) • q14 := by
  simp only [formalQ28,q14,map_add,map_zsmul,map_list_sum,List.map_map,
    Function.comp_def,formal_expansion_majorant,formal_expansion_selector,map_pow,
    map_sub,map_one,map_mul,formal_expansion_letter,letterPolynomial,plain,dagger,
    Bool.false_eq_true,ite_false,ite_true]
  have hsum : (quadraticEquations.map (fun x => (2:ℤ) • majorant14 x)).sum =
      (2:ℤ) • (quadraticEquations.map majorant14).sum := by
    have hs (ps : List Polynomial37) : (ps.map (fun p => (2:ℤ) • p)).sum = (2:ℤ) • ps.sum := by
      induction ps with
      | nil => simp
      | cons p ps ih => simp only [List.map_cons,List.sum_cons,smul_add,ih]
    simpa only [List.map_map,Function.comp_def] using hs (quadraticEquations.map majorant14)
  rw [hsum]
  simp only [smul_add,smul_smul,smul_pow]
  norm_num

theorem formal_scale_twice : (2:ℤ)*formalScale = quarticScale := by
  unfold formalScale quarticScale
  rw [show 4*J+125 = (4*J+124)+1 by omega,pow_succ]
  ring

theorem formal_expansion_signal : formalPrimitiveExpansion formalSignal = quarticSignal := by
  simp only [formalSignal,quarticSignal,map_mul,formal_expansion_letter,
    letterPolynomial,plain,dagger,Bool.false_eq_true,ite_false,ite_true]

theorem formal_expansion_signalAdj :
    formalPrimitiveExpansion formalSignalAdj = star quarticSignal := by
  have hW : star (dictionary D.W) = dictionary D.W := by
    change star (T 35) = T 35
    exact star_multiVariable 35
  simp only [formalSignalAdj,quarticSignal,map_mul,formal_expansion_letter,
    letterPolynomial,plain,dagger,Bool.false_eq_true,ite_false,ite_true,star_mul,star_star,hW,mul_assoc]

/-- The formal integer polynomial used by Appendix B expands to precisely
the original Gaussian-integer quartic; no coefficient or scale is changed. -/
theorem formal_expansion_fFlat : formalPrimitiveExpansion formalFFlat = fFlat := by
  simp only [formalFFlat,fFlat,flatPolynomial,map_add,map_neg,map_one,map_zsmul,
    formal_expansion_signal,formal_expansion_signalAdj,formal_expansion_q28,smul_smul]
  rw [mul_comm formalScale,formal_scale_twice]

end PolyCounterexample.Quartic
