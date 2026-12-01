module

public import PolyCounterexample.Proof.Quartic.ExactPenalties
public import PolyCounterexample.Proof.Algebra.ExactGroupRelations
public import PolyCounterexample.Proof.Algebra.ComplexEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

/-- The group-valued readouts; the selector slot is replaced by its spectral
average in `groupDictionary`. -/
def groupWords : Symbol → Word :=
  ![Readout.x,Readout.z,Readout.z2,Readout.z3,Readout.a,Readout.b,Readout.aPlus,
    Readout.d,Readout.e2,Readout.p,Readout.x*Readout.z,star Readout.d*Readout.e2,
    Readout.t,Readout.r,Readout.b*Readout.aPlus,Readout.q,Readout.v,Readout.ell,
    Readout.s,1,Readout.W,Readout.q*Readout.s*Readout.q]

def groupLetterValue (l : Letter) : Lambda :=
  if l.2 then (sixEvaluation (groupWords l.1))⁻¹ else sixEvaluation (groupWords l.1)

def groupShortValue : ShortWord → Lambda
  | .one a => groupLetterValue a
  | .two a b => groupLetterValue a*groupLetterValue b

theorem lambdaQ_square : lambdaQ*lambdaQ = 1 := sixTuple_involutions 5

theorem lambdaQ_inv : lambdaQ⁻¹ = lambdaQ := (eq_inv_of_mul_eq_one_left lambdaQ_square).symm

theorem lambdaS_inv : lambdaS⁻¹ = lambdaS := (eq_inv_of_mul_eq_one_left lambdaS_square).symm

theorem lambdaQS_braid : lambdaQ*lambdaS*lambdaQ = lambdaS*lambdaQ*lambdaS := by
  have h := congrArg (fun u : Lambda => u*(lambdaS⁻¹*lambdaQ⁻¹*lambdaS⁻¹)) lambdaQS_cube
  simp only [pow_succ,pow_zero] at h
  group at h
  simpa only [zpow_neg_one,lambdaQ_inv,lambdaS_inv] using h

/-- The explicit group words satisfy all thirty-one quadratic dictionary equations. -/
theorem group_quadratic_equations :
    ∀ LR ∈ quadraticEquations, groupShortValue LR.1 = groupShortValue LR.2 := by
  simp only [quadraticEquations,List.forall_mem_cons]
  and_intros
  · change sixEvaluation Readout.r = sixEvaluation Readout.t*sixEvaluation Readout.t
    rw [Readout.r,map_pow,pow_two]
  · change sixEvaluation Readout.v = sixEvaluation Readout.t*sixEvaluation Readout.r
    simp only [Readout.v,Readout.r,map_pow]
    group
  · change lambdaQ*sixEvaluation Readout.t = (sixEvaluation Readout.t)⁻¹*lambdaQ
    rw [sixEvaluation_t,lambdaQ,← map_inv,← map_mul,← map_mul]
    apply congrArg gammaInLambda
    calc qGamma*tGamma = (qGamma*tGamma*qGamma⁻¹)*qGamma := by group
         _ = tGamma⁻¹*qGamma := by rw [qGamma_t_conjugate]
  · change lambdaQ*sixEvaluation Readout.z = (sixEvaluation Readout.z)⁻¹*lambdaQ
    rw [sixEvaluation_z,lambdaQ,← map_inv,← map_mul,← map_mul]
    apply congrArg gammaInLambda
    calc qGamma*zGamma 0 = (qGamma*zGamma 0*qGamma⁻¹)*qGamma := by group
         _ = (zGamma 0)⁻¹*qGamma := by rw [qGamma_z_conjugate]
  · change sixEvaluation Readout.b*lambdaQ = lambdaQ*sixEvaluation Readout.a
    simp only [Readout.b,map_mul,sixEvaluation_q,mul_assoc,lambdaQ_square,mul_one]
  · change sixEvaluation Readout.aPlus*sixEvaluation Readout.r = sixEvaluation Readout.r*sixEvaluation Readout.a
    simp only [Readout.aPlus,map_mul,sixEvaluation_star]; group
  · change sixEvaluation Readout.z2*sixEvaluation Readout.r = sixEvaluation Readout.r*sixEvaluation Readout.z
    simp only [Readout.z2,map_mul,sixEvaluation_star]; group
  · change sixEvaluation Readout.r*sixEvaluation Readout.z3 = sixEvaluation Readout.z*sixEvaluation Readout.r
    simp only [Readout.z3,map_mul,sixEvaluation_star]; group
  · change sixEvaluation Readout.ell = sixEvaluation Readout.r*lambdaQ
    rw [Readout.ell,map_mul,sixEvaluation_q]
  · change sixEvaluation (Readout.x*Readout.z) = sixEvaluation Readout.x*sixEvaluation Readout.z
    exact map_mul _ _ _
  · change sixEvaluation (Readout.x*Readout.z)*(sixEvaluation Readout.x)⁻¹ = sixEvaluation Readout.d*sixEvaluation Readout.z
    simp only [Readout.d,sixEvaluation_commutator,map_mul]; group
  · change sixEvaluation Readout.e2*sixEvaluation Readout.ell = sixEvaluation Readout.ell*(sixEvaluation Readout.d)⁻¹
    have he : sixEvaluation Readout.ell*sixEvaluation Readout.ell = 1 := by
      rw [sixEvaluation_ell,← map_mul,ellGamma_square,map_one]
    simp only [Readout.e2,map_mul,sixEvaluation_star,mul_assoc,he,mul_one]
  · change sixEvaluation (star Readout.d*Readout.e2) = (sixEvaluation Readout.d)⁻¹*sixEvaluation Readout.e2
    rw [map_mul,sixEvaluation_star]
  · change sixEvaluation (star Readout.d*Readout.e2)*sixEvaluation Readout.d = sixEvaluation Readout.p*sixEvaluation Readout.e2
    simp only [Readout.p,map_mul,sixEvaluation_star]; group
  · change sixEvaluation Readout.a*sixEvaluation Readout.z2 = sixEvaluation Readout.p*sixEvaluation Readout.a
    rw [sixEvaluation_a,sixEvaluation_z2,sixEvaluation_p,← map_mul,← map_mul]
    apply congrArg gammaInLambda
    calc aGamma*zGamma 1 = (aGamma*zGamma 1*aGamma⁻¹)*aGamma := by group
         _ = productGamma*aGamma := by rw [aGamma_conjugate_z2]
  · change sixEvaluation Readout.v*sixEvaluation Readout.z = sixEvaluation Readout.z*sixEvaluation Readout.v
    simpa only [sixEvaluation_v,sixEvaluation_z] using ((vGamma_commutes_z 0).map gammaInLambda).eq
  · change sixEvaluation Readout.t*sixEvaluation Readout.x = sixEvaluation Readout.x*sixEvaluation Readout.t
    simpa only [sixEvaluation_t,sixEvaluation_x] using (tGamma_commutes_x.map gammaInLambda).eq
  · change sixEvaluation Readout.a*sixEvaluation Readout.x = sixEvaluation Readout.x*sixEvaluation Readout.a
    simpa only [sixEvaluation_a,sixEvaluation_x] using (aGamma_commutes_x.map gammaInLambda).eq
  · change sixEvaluation Readout.z*sixEvaluation Readout.z2 = sixEvaluation Readout.z2*sixEvaluation Readout.z
    simpa only [sixEvaluation_z,sixEvaluation_z2] using ((zGamma_commute 0 1).map gammaInLambda).eq
  · change sixEvaluation Readout.d*sixEvaluation Readout.x = sixEvaluation Readout.x*sixEvaluation Readout.d
    simpa only [sixEvaluation_d,sixEvaluation_x] using (commutatorGamma_commutes_x.map gammaInLambda).eq
  · change sixEvaluation Readout.d*sixEvaluation Readout.z2 = sixEvaluation Readout.z2*sixEvaluation Readout.d
    simpa only [sixEvaluation_d,sixEvaluation_z2] using ((commutatorGamma_commutes_z 1).map gammaInLambda).eq
  · change sixEvaluation Readout.a*sixEvaluation Readout.b = sixEvaluation Readout.b*sixEvaluation Readout.a
    simpa only [sixEvaluation_a,sixEvaluation_b] using (aGamma_commutes_b.map gammaInLambda).eq
  · change sixEvaluation Readout.b*sixEvaluation Readout.aPlus = sixEvaluation Readout.aPlus*sixEvaluation Readout.b
    simpa only [sixEvaluation_b,sixEvaluation_aPlus] using (bGamma_commutes_aPlus.map gammaInLambda).eq
  · change sixEvaluation (Readout.b*Readout.aPlus) = sixEvaluation Readout.b*sixEvaluation Readout.aPlus
    exact map_mul _ _ _
  · change sixEvaluation Readout.a*sixEvaluation Readout.aPlus = sixEvaluation (Readout.b*Readout.aPlus)*sixEvaluation Readout.a
    simpa only [sixEvaluation_a,sixEvaluation_aPlus,sixEvaluation.map_mul,sixEvaluation_b,← gammaInLambda.map_mul] using
      congrArg gammaInLambda aGamma_aPlus_crossing
  · change sixEvaluation Readout.a*sixEvaluation Readout.z = sixEvaluation Readout.z*sixEvaluation Readout.a
    rw [sixEvaluation_a,sixEvaluation_z,← map_mul,← map_mul]
    apply congrArg gammaInLambda
    calc aGamma*zGamma 0 = (aGamma*zGamma 0*aGamma⁻¹)*aGamma := by group
         _ = zGamma 0*aGamma := by rw [aGamma_conjugate_z0]
  · change sixEvaluation Readout.a*sixEvaluation Readout.z3 = sixEvaluation Readout.z3*sixEvaluation Readout.a
    rw [sixEvaluation_a,sixEvaluation_z3,← map_mul,← map_mul]
    apply congrArg gammaInLambda
    calc aGamma*zGamma 2 = (aGamma*zGamma 2*aGamma⁻¹)*aGamma := by group
         _ = zGamma 2*aGamma := by rw [aGamma_conjugate_z3]
  · change sixEvaluation Readout.W*sixEvaluation Readout.a = sixEvaluation Readout.a*sixEvaluation Readout.v
    simp only [Readout.W,map_mul,sixEvaluation_star]; group
  · change sixEvaluation Readout.x*lambdaS = lambdaS*sixEvaluation Readout.z
    simp only [Readout.x,map_mul,sixEvaluation_s,mul_assoc,lambdaS_square,mul_one]
  · change sixEvaluation (Readout.q*Readout.s*Readout.q)*lambdaQ = lambdaQ*lambdaS
    simp only [map_mul,sixEvaluation_s,sixEvaluation_q,mul_assoc,lambdaQ_square,mul_one]
  · change sixEvaluation (Readout.q*Readout.s*Readout.q)*lambdaS = lambdaS*lambdaQ
    simp only [map_mul,sixEvaluation_s,sixEvaluation_q]
    rw [lambdaQS_braid,mul_assoc,lambdaS_square,mul_one]
  · simp

end PolyCounterexample.Quartic
