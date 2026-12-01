module

public import PolyCounterexample.Spec.QuarticSeparation
public import PolyCounterexample.Proof.Algebra.MultiEvaluation
public import PolyCounterexample.Proof.Quartic.OperatorWitness
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- Evaluate complex free polynomials in the explicit group tuple. -/
def quarticWitnessEvaluation : MultiPolynomial 37 ℂ →ₐ[ℂ] GroupAlgebra Lambda := multiEval groupTuple37

/-- The group trace composed with evaluation in the explicit group tuple. -/
def quarticWitnessTrace : MultiPolynomial 37 ℂ →ₗ[ℂ] ℂ :=
  groupTraceLinear.comp quarticWitnessEvaluation.toLinearMap

theorem quarticWitnessTrace_square (p : MultiPolynomial 37 ℂ) :
    0 ≤ (quarticWitnessTrace (multiHermitianSquare p)).re := by
  change 0 ≤ (groupTrace (multiEval groupTuple37 (star p*p))).re
  rw [map_mul,multiEval_star _ groupTuple37_selfadjoint]
  exact groupTrace_positive _

theorem regularTrace_localizing (A B : QuarticOperator) (hA : star A = A) (hn : ‖A‖ ≤ 1) :
    0 ≤ (regularTrace (star B*(1-A^2)*B)).re := by
  have he : star B*(1-A^2)*B = star B*B-star (A*B)*(A*B) := by
    rw [mul_sub,sub_mul,mul_one,star_mul,hA,pow_two]
    simp only [mul_assoc]
  rw [he,map_sub,Complex.sub_re,regularTrace_square,regularTrace_square]
  have hb := A.le_opNorm (B (delta 1))
  have h : ‖(A*B) (delta 1)‖ ≤ ‖B (delta 1)‖ := by
    change ‖A (B (delta 1))‖ ≤ _
    exact hb.trans (by nlinarith [norm_nonneg (B (delta 1))])
  nlinarith [norm_nonneg ((A*B) (delta 1)),norm_nonneg (B (delta 1))]

theorem quarticWitnessTrace_localizing (jb : Fin 37 × MultiPolynomial 37 ℂ) :
    0 ≤ (quarticWitnessTrace (multiLocalizingSquare jb)).re := by
  change 0 ≤ (groupTrace (multiEval groupTuple37 (star jb.2*(1-multiVariable jb.1^2)*jb.2))).re
  rw [map_mul,map_mul,map_sub,map_one,map_pow,multiEval_variable,
    multiEval_star _ groupTuple37_selfadjoint,← regularTrace_algebra]
  simp only [map_mul,map_sub,map_one,map_pow,regularAlgebra_star]
  exact regularTrace_localizing (operatorTuple37 jb.1) _
    (operatorTuple37_selfadjoint jb.1).star_eq (operatorTuple37_norm jb.1)

theorem quarticWitnessTrace_quadratic {p : MultiPolynomial 37 ℂ}
    (hp : p ∈ multiContractionQuadraticModule 37) : 0 ≤ (quarticWitnessTrace p).re := by
  obtain ⟨as,bs,rfl⟩ := hp
  have ha : 0 ≤ (quarticWitnessTrace (as.map multiHermitianSquare).sum).re := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,map_add,Complex.add_re]
      exact add_nonneg (quarticWitnessTrace_square a) ih
  have hb : 0 ≤ (quarticWitnessTrace (bs.map multiLocalizingSquare).sum).re := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons,map_add,Complex.add_re]
      exact add_nonneg (quarticWitnessTrace_localizing b) ih
  simpa only [map_add,Complex.add_re] using add_nonneg ha hb

theorem quarticWitnessTrace_commutator (a b : MultiPolynomial 37 ℂ) :
    quarticWitnessTrace (a*b-b*a) = 0 := by
  change groupTrace (quarticWitnessEvaluation (a*b-b*a)) = 0
  rw [map_sub,map_mul,map_mul,groupTrace_sub,groupTrace_mul_comm,sub_self]

theorem quarticWitnessTrace_commutatorSpan {c : MultiPolynomial 37 ℂ}
    (hc : c ∈ multiCommutatorSpan 37) : quarticWitnessTrace c = 0 := by
  have h : multiCommutatorSpan 37 ≤ LinearMap.ker quarticWitnessTrace := by
    apply Submodule.span_le.mpr
    rintro c ⟨a,b,rfl⟩
    exact quarticWitnessTrace_commutator a b
  exact h hc

theorem quarticWitnessTrace_perturb (p : Polynomial37) (ε : ℝ) :
    (quarticWitnessTrace (complexify37 p+algebraMap ℂ (MultiPolynomial 37 ℂ) (ε : ℂ))).re =
      (groupTrace (evalGaussian groupTuple37 p)).re+ε := by
  rw [map_add,Complex.add_re]
  change (groupTrace (evalGaussian groupTuple37 p)).re+
    (groupTrace (multiEval groupTuple37 (algebraMap ℂ (MultiPolynomial 37 ℂ) (ε : ℂ)))).re = _
  rw [(multiEval groupTuple37).commutes,groupTrace_constant]
  rfl

open scoped Pointwise in
/-- The witness trace separates both negative polynomials from the contraction quadratic module. -/
theorem quartic_separation : QuarticSeparation := by
  intro ε _hε hε p hp hcert
  have hneg : groupTrace (evalGaussian groupTuple37 p) = -1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact fFlat_group_negative
    · exact fFour_group_negative
  obtain ⟨m,hm,c,hc,he⟩ := Set.mem_add.mp hcert
  have hv := congrArg (fun p => (quarticWitnessTrace p).re) he
  rw [map_add,quarticWitnessTrace_commutatorSpan hc,add_zero,quarticWitnessTrace_perturb,hneg] at hv
  have hn := quarticWitnessTrace_quadratic hm
  norm_num at hv
  linarith

end PolyCounterexample.Quartic
