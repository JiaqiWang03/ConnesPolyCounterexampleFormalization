module

public import PolyCounterexample.Proof.Algebra.SixInvolutions
public import PolyCounterexample.Proof.Algebra.IntegralRelations
public import PolyCounterexample.Proof.Algebra.ProductRoot
public import PolyCounterexample.Proof.Algebra.GroupEvaluation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- The group homomorphism evaluating words at the six involution generators. -/
def sixEvaluation : Word →* Lambda := FreeMonoid.lift sixTuple

/-- Computes the six-involution evaluation of the certificate expression `star`. -/
@[simp] theorem sixEvaluation_star (w : Word) : sixEvaluation (star w) = (sixEvaluation w)⁻¹ :=
  word_inverse sixTuple sixTuple_involutions w

/-- Computes the six-involution evaluation of the certificate expression `X1`. -/
@[simp] theorem sixEvaluation_X1 : sixEvaluation X1 = sixTuple 0 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (0 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `X2`. -/
@[simp] theorem sixEvaluation_X2 : sixEvaluation X2 = sixTuple 1 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (1 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `X3`. -/
@[simp] theorem sixEvaluation_X3 : sixEvaluation X3 = sixTuple 2 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (2 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `X4`. -/
@[simp] theorem sixEvaluation_X4 : sixEvaluation X4 = sixTuple 3 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (3 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `X5`. -/
@[simp] theorem sixEvaluation_X5 : sixEvaluation X5 = sixTuple 4 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (4 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `X6`. -/
@[simp] theorem sixEvaluation_X6 : sixEvaluation X6 = sixTuple 5 := by
  change FreeMonoid.lift sixTuple (FreeMonoid.of (5 : Fin 6)) = _
  simp

/-- Computes the six-involution evaluation of the certificate expression `s`. -/
@[simp] theorem sixEvaluation_s : sixEvaluation Readout.s = lambdaS := by
  rw [Readout.s,sixEvaluation_X1]; rfl

/-- Computes the six-involution evaluation of the certificate expression `q`. -/
@[simp] theorem sixEvaluation_q : sixEvaluation Readout.q = lambdaQ := by
  rw [Readout.q,sixEvaluation_X6]; rfl

/-- Computes the six-involution evaluation of the certificate expression `a`. -/
@[simp] theorem sixEvaluation_a : sixEvaluation Readout.a = gammaInLambda aGamma := by
  simpa only [Readout.a,sixEvaluation.map_mul,sixEvaluation_X2,sixEvaluation_X3] using sixTuple_a

/-- Computes the six-involution evaluation of the certificate expression `t`. -/
@[simp] theorem sixEvaluation_t : sixEvaluation Readout.t = gammaInLambda tGamma := by
  simpa only [Readout.t,sixEvaluation.map_mul,sixEvaluation_X4,sixEvaluation_X6] using sixTuple_t

/-- Computes the six-involution evaluation of the certificate expression `z`. -/
@[simp] theorem sixEvaluation_z : sixEvaluation Readout.z = gammaInLambda (zGamma 0) := by
  simp only [Readout.z,sixEvaluation.map_mul,sixEvaluation_X5,sixEvaluation_X6]
  exact sixTuple_z

/-- Computes the six-involution evaluation of the certificate expression `x`. -/
@[simp] theorem sixEvaluation_x : sixEvaluation Readout.x = gammaInLambda xGamma := by
  simp only [Readout.x,sixEvaluation.map_mul,sixEvaluation_s,sixEvaluation_z]
  exact lambdaS_swaps_z_x.trans lambdaX_eq

/-- Computes the six-involution evaluation of the certificate expression `r`. -/
@[simp] theorem sixEvaluation_r : sixEvaluation Readout.r = gammaInLambda cycleGamma := by
  rw [Readout.r,map_pow,sixEvaluation_t,← map_pow,tGamma_square]

/-- Computes the six-involution evaluation of the certificate expression `v`. -/
@[simp] theorem sixEvaluation_v : sixEvaluation Readout.v = gammaInLambda enlargedV := by
  rw [Readout.v,map_pow,sixEvaluation_t,← map_pow,tGamma_cube]

/-- Computes the six-involution evaluation of the certificate expression `z2`. -/
@[simp] theorem sixEvaluation_z2 : sixEvaluation Readout.z2 = gammaInLambda (zGamma 1) := by
  simp only [Readout.z2,sixEvaluation.map_mul,sixEvaluation_r,sixEvaluation_z,sixEvaluation_star,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul,cycleGamma_z0]

/-- Computes the six-involution evaluation of the certificate expression `z3`. -/
@[simp] theorem sixEvaluation_z3 : sixEvaluation Readout.z3 = gammaInLambda (zGamma 2) := by
  simp only [Readout.z3,sixEvaluation.map_mul,sixEvaluation_r,sixEvaluation_z,sixEvaluation_star,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul,cycleGamma_inv_z0]

/-- Computes the six-involution evaluation of the certificate expression `aPlus`. -/
@[simp] theorem sixEvaluation_aPlus : sixEvaluation Readout.aPlus = gammaInLambda aPlusGamma := by
  simp only [Readout.aPlus,sixEvaluation.map_mul,sixEvaluation_r,sixEvaluation_a,sixEvaluation_star,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul,cycleGamma_conjugate_a]

/-- Computes the six-involution evaluation of the certificate expression `b`. -/
@[simp] theorem sixEvaluation_b : sixEvaluation Readout.b = gammaInLambda bGamma := by
  simp only [Readout.b,sixEvaluation.map_mul,sixEvaluation_q,sixEvaluation_a,lambdaQ,← gammaInLambda.map_mul,qGamma_conjugate_a]

/-- Computes the six-involution evaluation of the certificate expression `commutator`. -/
@[simp] theorem sixEvaluation_commutator (u v : Word) :
    sixEvaluation (Readout.commutator u v) =
      sixEvaluation u*sixEvaluation v*(sixEvaluation u)⁻¹*(sixEvaluation v)⁻¹ := by
  simp only [Readout.commutator,sixEvaluation.map_mul,sixEvaluation_star]

/-- Computes the six-involution evaluation of the certificate expression `d`. -/
@[simp] theorem sixEvaluation_d : sixEvaluation Readout.d = gammaInLambda commutatorGamma := by
  simp only [Readout.d,sixEvaluation_commutator,sixEvaluation_x,sixEvaluation_z,commutatorGamma,
    gammaInLambda.map_mul,gammaInLambda.map_inv]

/-- Computes the six-involution evaluation of the certificate expression `ell`. -/
@[simp] theorem sixEvaluation_ell : sixEvaluation Readout.ell = gammaInLambda ellGamma := by
  simp only [Readout.ell,sixEvaluation.map_mul,sixEvaluation_r,sixEvaluation_q,lambdaQ,ellGamma,gammaInLambda.map_mul]

/-- Computes the six-involution evaluation of the certificate expression `e2`. -/
@[simp] theorem sixEvaluation_e2 : sixEvaluation Readout.e2 = gammaInLambda e2Gamma := by
  simp only [Readout.e2,sixEvaluation.map_mul,sixEvaluation_ell,sixEvaluation_star,sixEvaluation_d,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul,ellGamma_conjugate_commutator]

/-- Computes the six-involution evaluation of the certificate expression `p`. -/
@[simp] theorem sixEvaluation_p : sixEvaluation Readout.p = gammaInLambda productGamma := by
  simp only [Readout.p,sixEvaluation.map_mul,sixEvaluation_star,sixEvaluation_d,sixEvaluation_e2,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul,productGamma_commutator]

/-- Computes the six-involution evaluation of the certificate expression `W`. -/
@[simp] theorem sixEvaluation_W : sixEvaluation Readout.W = gammaInLambda enlargedW := by
  simp only [Readout.W,sixEvaluation.map_mul,sixEvaluation_a,sixEvaluation_v,sixEvaluation_star,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul]
  rfl

/-- Computes the six-involution evaluation of the certificate expression `signal`. -/
@[simp] theorem sixEvaluation_signal : sixEvaluation Readout.signal = lambdaSignal := by
  simp only [Readout.signal,sixEvaluation.map_mul,sixEvaluation_star,sixEvaluation_z2,sixEvaluation_W,
    ← gammaInLambda.map_inv,← gammaInLambda.map_mul]
  rfl

/-- The signal word `omega` evaluates to `lambdaSignal`. -/
theorem sixEvaluation_omega : sixEvaluation omega = lambdaSignal := by
  change FreeMonoid.lift sixTuple omega = lambdaSignal
  rw [← eval_signal sixTuple sixTuple_involutions]
  exact sixEvaluation_signal

end PolyCounterexample.GroupModel
