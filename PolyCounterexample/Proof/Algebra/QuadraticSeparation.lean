module

public import PolyCounterexample.Proof.Algebra.ComplexEvaluation
public import PolyCounterexample.Proof.Algebra.ExactGroupRelations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

open GroupModel

/-- Evaluates complex polynomials in the concrete group algebra. -/
def witnessEvaluation : ComplexPolynomial →ₐ[ℂ] GroupAlgebra Lambda :=
  evalComplex (fun j => groupUnit (sixTuple j))

/-- The concrete group trace pulled back to complex polynomials. -/
def witnessTrace : ComplexPolynomial →ₗ[ℂ] ℂ := groupTraceLinear.comp witnessEvaluation.toLinearMap

/-- The witness trace is nonnegative on Hermitian squares. -/
theorem witnessTrace_square (a : ComplexPolynomial) : 0 ≤ (witnessTrace (hermitianSquare a)).re := by
  change 0 ≤ (groupTrace (evalComplex (fun j => groupUnit (sixTuple j)) (adjoint a*a))).re
  rw [map_mul,evalComplex_adjoint _ (fun j => groupUnit_selfadjoint (sixTuple_involutions j))]
  exact groupTrace_positive _

/-- Every evaluated witness variable squares to one. -/
theorem witnessEvaluation_variable_square (j : Fin 6) : witnessEvaluation (complexVariable j)^2 = 1 := by
  rw [witnessEvaluation,evalComplex_variable,pow_two,← map_mul,sixTuple_involutions,map_one]

/-- The witness trace annihilates every localizing square. -/
theorem witnessTrace_localizing (jb : Fin 6 × ComplexPolynomial) :
    witnessTrace (localizingSquare jb) = 0 := by
  change groupTrace (witnessEvaluation (localizingSquare jb)) = 0
  simp only [localizingSquare,map_mul,map_sub,map_one,map_pow,witnessEvaluation_variable_square,
    sub_self,mul_zero,zero_mul,groupTrace_zero]

/-- The witness trace is nonnegative on the contraction quadratic module. -/
theorem witnessTrace_quadratic {p : ComplexPolynomial} (hp : p ∈ contractionQuadraticModule) :
    0 ≤ (witnessTrace p).re := by
  obtain ⟨as,bs,rfl⟩ := hp
  have ha : 0 ≤ (witnessTrace (as.map hermitianSquare).sum).re := by
    induction as with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.sum_cons,map_add,Complex.add_re]
      exact add_nonneg (witnessTrace_square a) ih
  have hb : witnessTrace (bs.map localizingSquare).sum = 0 := by
    induction bs with
    | nil => simp
    | cons b bs ih => simp only [List.map_cons,List.sum_cons,map_add,witnessTrace_localizing,ih,add_zero]
  simpa only [map_add,hb,add_zero] using ha

/-- The witness trace annihilates commutators. -/
theorem witnessTrace_commutator (a b : ComplexPolynomial) : witnessTrace (a*b-b*a) = 0 := by
  change groupTrace (witnessEvaluation (a*b-b*a)) = 0
  rw [map_sub,map_mul,map_mul,groupTrace_sub,groupTrace_mul_comm,sub_self]

/-- The witness trace annihilates the span of commutators. -/
theorem witnessTrace_commutatorSpan {c : ComplexPolynomial} (hc : c ∈ commutatorSpan) :
    witnessTrace c = 0 := by
  have h : commutatorSpan ≤ LinearMap.ker witnessTrace := by
    apply Submodule.span_le.mpr
    rintro c ⟨a,b,rfl⟩
    exact witnessTrace_commutator a b
  exact h hc

/-- The witness trace of the complexified fixed polynomial is `-1`. -/
theorem witnessTrace_f : witnessTrace fComplex = -1 := by
  change groupTrace (evalComplex (fun j => groupUnit (sixTuple j)) (complexify f)) = -1
  rw [evalComplex_complexify]
  exact concrete_polynomial_negative

/-- A real scalar perturbation shifts the witness trace by the same amount. -/
theorem witnessTrace_perturb (ε : ℝ) :
    (witnessTrace (fComplex+complexConstant (ε : ℂ))).re = -1+ε := by
  rw [map_add,witnessTrace_f]
  have hc : witnessTrace (complexConstant (ε : ℂ)) = (ε : ℂ) := by
    change groupTrace (evalComplex (fun j => groupUnit (sixTuple j)) (complexConstant (ε : ℂ))) = _
    rw [evalComplex_constant,groupTrace_constant]
  rw [hc,Complex.add_re]
  simp

/-- Corollary 5.12 over C⟨X₁,…,X₆⟩, proved using the concrete group trace. -/
theorem quadratic_separation : QuadraticSeparation := by
  intro ε _hε hε hcert
  obtain ⟨m,hm,c,hc,he⟩ := Set.mem_add.mp hcert
  have hv := congrArg (fun p => (witnessTrace p).re) he
  rw [map_add,witnessTrace_commutatorSpan hc,add_zero,witnessTrace_perturb] at hv
  have hn := witnessTrace_quadratic hm
  linarith

end PolyCounterexample
