module

public import PolyCounterexample.Proof.Algebra.RootRelations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- Conjugation by the common reflection transforms elementary roots. -/
theorem qGamma_conjugate_elementary (r : Root) (c : Laurent) :
    qGamma*elementaryGamma r c*qGamma⁻¹ =
      elementaryGamma (reflectedRoot r)
        (reflectedCoefficient r (ringAction (permutationIntegral exponentSwap) c)) := by
  have hf : qGamma = enlargedBase thetaElement*integralInGamma (permutationIntegral exponentSwap) :=
    map_mul enlargedBase _ _
  calc
    _ = enlargedBase thetaElement *
        (integralInGamma (permutationIntegral exponentSwap)*elementaryGamma r c*
          (integralInGamma (permutationIntegral exponentSwap))⁻¹) *
        (enlargedBase thetaElement)⁻¹ := by rw [hf]; group
    _ = _ := by rw [integral_conjugate_elementary,thetaGamma_conjugate_elementary]

/-- The product of the cycle and common reflection in the enlarged group. -/
def ellGamma : EnlargedGamma := cycleGamma*qGamma

/-- The root-21 elementary coordinate in the enlarged group. -/
def e2Gamma : EnlargedGamma := elementaryGamma root21 (xi 1)

/-- The product root associated with the first two axis coefficients. -/
def productGamma : EnlargedGamma := elementaryGamma root31 (xi 0*xi 1)

/-- The product of the cycle and common reflection squares to one. -/
theorem ellGamma_square : ellGamma*ellGamma = 1 := by
  calc
    _ = cycleGamma*(qGamma*cycleGamma*qGamma⁻¹)*(qGamma*qGamma) := by dsimp only [ellGamma]; group
    _ = 1 := by rw [qGamma_cycle_conjugate,qGamma_square,mul_inv_cancel,mul_one]

/-- Conjugation by `ellGamma` transforms the distinguished commutator as required. -/
theorem ellGamma_conjugate_commutator : ellGamma*commutatorGamma⁻¹*ellGamma = e2Gamma := by
  have hq : qGamma*commutatorGamma⁻¹*qGamma⁻¹ = elementaryGamma root21 (xi 0) := by
    rw [commutatorGamma_elementary,elementaryGamma_inv,neg_neg,qGamma_conjugate_elementary,
      permutation_xi,exponentSwap_zero]
    rfl
  have he : ellGamma⁻¹ = ellGamma := (eq_inv_of_mul_eq_one_left ellGamma_square).symm
  calc
    _ = ellGamma*commutatorGamma⁻¹*ellGamma⁻¹ := by rw [he]
    _ = cycleGamma*(qGamma*commutatorGamma⁻¹*qGamma⁻¹)*cycleGamma⁻¹ := by
      dsimp only [ellGamma]
      group
    _ = cycleGamma*elementaryGamma root21 (xi 0)*cycleGamma⁻¹ := by rw [hq]
    _ = e2Gamma := by
      rw [cycleGamma,integral_conjugate_elementary,permutation_xi]
      rfl

/-- The product root satisfies the required commutator identity. -/
theorem productGamma_commutator :
    commutatorGamma⁻¹*e2Gamma*commutatorGamma*e2Gamma⁻¹ = productGamma := by
  rw [commutatorGamma_elementary,elementaryGamma_inv,neg_neg]
  change rootInGamma (elementaryEL root32 (xi 0))*rootInGamma (elementaryEL root21 (xi 1))*
    rootInGamma (elementaryEL root32 (-xi 0))*(rootInGamma (elementaryEL root21 (xi 1)))⁻¹ =
    rootInGamma (elementaryEL root31 (xi 0*xi 1))
  rw [← map_inv,← map_mul,← map_mul,← map_mul]
  apply congrArg rootInGamma
  apply Subtype.ext
  change elem root32 (xi 0)*elem root21 (xi 1)*elem root32 (-xi 0)*(elem root21 (xi 1))⁻¹ =
    elem root31 (xi 0*xi 1)
  rw [← elem_inv]
  exact chain_commutator (by decide : (2 : Axis) ≠ 1) (by decide) (by decide) (xi 0) (xi 1)

/-- Conjugation by the principal shear transforms the third root as required. -/
theorem aGamma_conjugate_z2 : aGamma*zGamma 1*aGamma⁻¹ = productGamma := by
  rw [aGamma,zGamma_elementary,integral_conjugate_elementary]
  have hc : ringAction (integralShear root12) (xi 1) = xi 0*xi 1 := by
    simpa [xi,root12,source,target,signMul,mul_comm] using shear_coefficient root12 true true 1
  rw [hc]
  rfl

end PolyCounterexample.GroupModel
