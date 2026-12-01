module

public import PolyCounterexample.Proof.Algebra.GroupCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.LaurentModel

/-- Da = diag(1,-1,-1) in the integral-action component. -/
def diagonalA : IntegralGroup where
  val := !![1,0,0;0,-1,0;0,0,-1]
  inv := !![1,0,0;0,-1,0;0,0,-1]
  val_inv := by decide
  inv_val := by decide

/-- The diagonal sign matrix squares to one. -/
theorem diagonalA_square : diagonalA*diagonalA = 1 := by decide

/-- Conjugation by the diagonal sign matrix inverts the shear. -/
theorem diagonalA_inverts_shear : diagonalA*integralShear root12*diagonalA⁻¹ = (integralShear root12)⁻¹ := by decide

/-- The diagonal sign involution in the enlarged group. -/
def dGamma : EnlargedGamma := integralInGamma diagonalA

/-- The enlarged diagonal sign involution squares to one. -/
theorem dGamma_square : dGamma*dGamma = 1 := by rw [dGamma, ← map_mul, diagonalA_square, map_one]

/-- Conjugation by `dGamma` inverts the principal shear. -/
theorem dGamma_a_conjugate : dGamma*aGamma*dGamma⁻¹ = aGamma⁻¹ := by
  rw [dGamma,aGamma,← map_inv,← map_mul,← map_mul,diagonalA_inverts_shear,map_inv]

/-- Conjugation by the common reflection transforms the axis roots. -/
theorem qGamma_z_conjugate : qGamma*zGamma 0*qGamma⁻¹ = (zGamma 0)⁻¹ := by
  let zH : threeRootSubgroup := ⟨zMatrix 0,z_mem_threeRoot⟩
  have h := qGamma_conjugate zH
  have he : firstTransposition zH = zH⁻¹ := Subtype.ext (theta_z 0)
  rw [he,map_inv] at h
  exact h

/-- The stated product of involutions is again an involution. -/
theorem product_involution {G : Type*} [Group G] (u q : G)
    (hq : q*q = 1) (hu : q*u*q⁻¹ = u⁻¹) : (u*q)*(u*q) = 1 := by
  calc
    _ = u*(q*u*q⁻¹)*(q*q) := by group
    _ = 1 := by rw [hu,hq,mul_inv_cancel,mul_one]

/-- The exact six coordinates (s₀,a₀Da,Da,t₀q₀,z₀q₀,q₀) of (2.14). -/
def sixTuple : Fin 6 → Lambda :=
  ![lambdaS,gammaInLambda (aGamma*dGamma),gammaInLambda dGamma,
    gammaInLambda (tGamma*qGamma),gammaInLambda (zGamma 0*qGamma),lambdaQ]

/-- Every entry of the six-tuple is an involution. -/
theorem sixTuple_involutions : ∀ j, sixTuple j*sixTuple j = 1 := by
  intro j
  fin_cases j
  · exact lambdaS_square
  · change gammaInLambda (aGamma*dGamma)*gammaInLambda (aGamma*dGamma) = 1
    rw [← map_mul,product_involution aGamma dGamma dGamma_square dGamma_a_conjugate,map_one]
  · change gammaInLambda dGamma*gammaInLambda dGamma = 1
    rw [← map_mul,dGamma_square,map_one]
  · change gammaInLambda (tGamma*qGamma)*gammaInLambda (tGamma*qGamma) = 1
    rw [← map_mul,product_involution tGamma qGamma qGamma_square qGamma_t_conjugate,map_one]
  · change gammaInLambda (zGamma 0*qGamma)*gammaInLambda (zGamma 0*qGamma) = 1
    rw [← map_mul,product_involution (zGamma 0) qGamma qGamma_square qGamma_z_conjugate,map_one]
  · change gammaInLambda qGamma*gammaInLambda qGamma = 1
    rw [← map_mul,qGamma_square,map_one]

/-- Computes the principal-shear entry of the six-tuple. -/
theorem sixTuple_a : sixTuple 1*sixTuple 2 = gammaInLambda aGamma := by
  change gammaInLambda (aGamma*dGamma)*gammaInLambda dGamma = _
  rw [← map_mul,mul_assoc,dGamma_square,mul_one]

/-- The six-tuple entries corresponding to `t` are involutions. -/
theorem sixTuple_t : sixTuple 3*sixTuple 5 = gammaInLambda tGamma := by
  change gammaInLambda (tGamma*qGamma)*gammaInLambda qGamma = _
  rw [← map_mul,mul_assoc,qGamma_square,mul_one]

/-- The six-tuple entries corresponding to `z` are involutions. -/
theorem sixTuple_z : sixTuple 4*sixTuple 5 = lambdaZ := by
  change gammaInLambda (zGamma 0*qGamma)*gammaInLambda qGamma = _
  rw [← map_mul,mul_assoc,qGamma_square,mul_one]
  rfl

end PolyCounterexample.GroupModel
