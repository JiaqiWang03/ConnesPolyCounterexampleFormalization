module

public import PolyCounterexample.Proof.Algebra.RootRelations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.ElementaryMatrix ThomGame.LaurentModel

/-- The root-13 shear coordinate in the enlarged group. -/
def bGamma : EnlargedGamma := integralInGamma (integralShear root13)

/-- The root-23 shear coordinate in the enlarged group. -/
def aPlusGamma : EnlargedGamma := integralInGamma (integralShear root23)

/-- Conjugation by `qGamma` permutes integral coordinates. -/
theorem qGamma_integral_conjugate (A : IntegralGroup) :
    qGamma*integralInGamma A*qGamma⁻¹ = integralInGamma
      (permutationIntegral exponentSwap*A*(permutationIntegral exponentSwap)⁻¹) := by
  change enlargedBase qBase*enlargedBase (enlargedIntegralHom A)*(enlargedBase qBase)⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul,qBase_integral_conjugate]
  rfl

/-- The common reflection sends the principal shear to `bGamma`. -/
theorem qGamma_conjugate_a : qGamma*aGamma*qGamma = bGamma := by
  have hi : qGamma⁻¹ = qGamma := (eq_inv_of_mul_eq_one_left qGamma_square).symm
  have h := qGamma_integral_conjugate (integralShear root12)
  rw [hi] at h
  rw [aGamma,h]
  apply congrArg integralInGamma
  decide

/-- The axis cycle sends the principal shear to `aPlusGamma`. -/
theorem cycleGamma_conjugate_a : cycleGamma*aGamma*cycleGamma⁻¹ = aPlusGamma := by
  change integralInGamma _*integralInGamma _*(integralInGamma _)⁻¹ = _
  rw [← map_inv,← map_mul,← map_mul]
  apply congrArg integralInGamma
  decide

/-- The principal shear commutes with `bGamma`. -/
theorem aGamma_commutes_b : Commute aGamma bGamma :=
  (elem_commute root12 root13 (by decide) (1 : ℤ) 1).map integralInGamma

/-- The two designated integral shear coordinates commute. -/
theorem bGamma_commutes_aPlus : Commute bGamma aPlusGamma :=
  (elem_commute root13 root23 (by decide) (1 : ℤ) 1).map integralInGamma

/-- The principal shear and the root-23 shear satisfy the crossing relation. -/
theorem aGamma_aPlus_crossing : aGamma*aPlusGamma = bGamma*aPlusGamma*aGamma := by
  change integralInGamma _*integralInGamma _ = integralInGamma _*integralInGamma _*integralInGamma _
  simp only [← map_mul]
  apply congrArg integralInGamma
  decide

end PolyCounterexample.GroupModel
