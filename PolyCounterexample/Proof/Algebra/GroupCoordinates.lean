module

public import PolyCounterexample.Proof.Algebra.LambdaGroup
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open ThomGame.Compressor ThomGame.LaurentModel

/-- The cyclic permutation of the three axes. -/
def cyclePermutation : Equiv.Perm Axis := finRotate 3

/-- The three-axis cycle has cube equal to the identity. -/
theorem cyclePermutation_cube : cyclePermutation^3 = 1 := by decide

/-- Conjugation by the swap turns the axis cycle into its inverse. -/
theorem swap_cycle_inverse : exponentSwap*cyclePermutation*exponentSwap⁻¹ = cyclePermutation⁻¹ := by decide

/-- The inclusion of integral matrices into the enlarged group. -/
def integralInGamma : IntegralGroup →* EnlargedGamma := enlargedBase.comp enlargedIntegralHom

/-- The inclusion of elementary Laurent matrices into the enlarged group. -/
def rootInGamma : LaurentEL →* EnlargedGamma := enlargedBase.comp enlargedELHom

/-- The axis cycle viewed in the enlarged group. -/
def cycleGamma : EnlargedGamma := integralInGamma (permutationIntegral cyclePermutation)

/-- The reflection-cycled element used as a coordinate generator. -/
def tGamma : EnlargedGamma := cycleGamma^2*enlargedV

/-- The principal shear coordinate in the enlarged group. -/
def aGamma : EnlargedGamma := integralInGamma (integralShear root12)

/-- The axis-indexed root coordinates in the enlarged group. -/
def zGamma (i : Axis) : EnlargedGamma := rootInGamma (zInEL i)

/-- The enlarged axis cycle has cube equal to one. -/
theorem cycleGamma_cube : cycleGamma^3 = 1 := by
  rw [cycleGamma, ← map_pow, ← map_pow, cyclePermutation_cube, map_one, map_one]

/-- The enlarged axis cycle commutes with the designated reflection. -/
theorem cycleGamma_commutes_v : Commute cycleGamma enlargedV :=
  (enlargedV_commutes (enlargedPermutation_mem cyclePermutation)).symm

/-- The fourth power of the enlarged axis cycle is the cycle itself. -/
theorem cycleGamma_four : cycleGamma^4 = cycleGamma := by
  rw [show 4 = 3+1 from rfl,pow_add,cycleGamma_cube,pow_one,one_mul]

/-- The sixth power of the enlarged axis cycle is one. -/
theorem cycleGamma_six : cycleGamma^6 = 1 := by
  rw [show 6 = 3*2 from rfl,pow_mul,cycleGamma_cube,one_pow]

/-- The designated enlarged reflection satisfies the stated cube identity. -/
theorem enlargedV_cube : enlargedV^3 = enlargedV := by
  rw [pow_succ,pow_two,enlargedV_square,one_mul]

/-- Computes the square of the reflected cycle coordinate. -/
theorem tGamma_square : tGamma^2 = cycleGamma := by
  rw [tGamma,(cycleGamma_commutes_v.pow_left 2).mul_pow, ← pow_mul]
  rw [show 2*2 = 4 from rfl,cycleGamma_four,pow_two,enlargedV_square,mul_one]

/-- Computes the cube of the reflected cycle coordinate. -/
theorem tGamma_cube : tGamma^3 = enlargedV := by
  rw [tGamma,(cycleGamma_commutes_v.pow_left 2).mul_pow, ← pow_mul]
  rw [show 2*3 = 6 from rfl,cycleGamma_six,enlargedV_cube,one_mul]

/-- The sixth power of the reflected cycle coordinate is one. -/
theorem tGamma_six : tGamma^6 = 1 := by
  rw [show 6 = 3*2 from rfl,pow_mul,tGamma_cube,pow_two,enlargedV_square]

/-- Conjugation by the common base reflection permutes integral coordinates. -/
theorem qBase_integral_conjugate (A : IntegralGroup) :
    qBase*enlargedIntegralHom A*qBase⁻¹ = enlargedIntegralHom
      (permutationIntegral exponentSwap*A*(permutationIntegral exponentSwap)⁻¹) := by
  let P := enlargedIntegralHom (permutationIntegral exponentSwap)
  have hi : P*enlargedIntegralHom A*P⁻¹ = enlargedIntegralHom
      (permutationIntegral exponentSwap*A*(permutationIntegral exponentSwap)⁻¹) := by
    simp only [P,map_mul,map_inv]
  calc
    _ = thetaElement*(P*enlargedIntegralHom A*P⁻¹)*thetaElement⁻¹ := by
      dsimp only [qBase,P]
      group
    _ = thetaElement*enlargedIntegralHom
      (permutationIntegral exponentSwap*A*(permutationIntegral exponentSwap)⁻¹)*thetaElement⁻¹ := by rw [hi]
    _ = _ := by
      rw [(thetaElement_commutes_integral _).eq, mul_assoc, mul_inv_cancel, mul_one]

/-- Conjugation by the common reflection transforms the enlarged axis cycle. -/
theorem qGamma_cycle_conjugate : qGamma*cycleGamma*qGamma⁻¹ = cycleGamma⁻¹ := by
  change enlargedBase qBase*enlargedBase (enlargedIntegralHom (permutationIntegral cyclePermutation))*
    (enlargedBase qBase)⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul, qBase_integral_conjugate,
    ← map_inv, ← map_mul, ← map_mul, swap_cycle_inverse, map_inv, map_inv, map_inv]
  rfl

/-- The common reflection commutes with the designated enlarged reflection. -/
theorem qGamma_commutes_v : Commute qGamma enlargedV := (enlargedV_commutes qBase_mem).symm

/-- Conjugation by the common reflection transforms `tGamma` as required. -/
theorem qGamma_t_conjugate : qGamma*tGamma*qGamma⁻¹ = tGamma⁻¹ := by
  have he : qGamma*cycleGamma^2*qGamma⁻¹ = cycleGamma⁻¹^2 := by
    rw [← conj_pow, qGamma_cycle_conjugate]
  have hv : qGamma*enlargedV*qGamma⁻¹ = enlargedV := by
    rw [qGamma_commutes_v.eq,mul_assoc,mul_inv_cancel,mul_one]
  calc
    _ = (qGamma*cycleGamma^2*qGamma⁻¹)*(qGamma*enlargedV*qGamma⁻¹) := by
      dsimp only [tGamma]
      group
    _ = cycleGamma⁻¹^2*enlargedV := by rw [he,hv]
    _ = tGamma⁻¹ := by
      rw [tGamma,mul_inv_rev,← inv_pow,
        (eq_inv_of_mul_eq_one_left enlargedV_square).symm]
      exact (cycleGamma_commutes_v.pow_left 2).inv_left.eq

end PolyCounterexample.GroupModel
