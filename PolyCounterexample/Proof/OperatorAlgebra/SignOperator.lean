module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.OperatorRounding

open scoped CStarAlgebra
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The nonnegative spectral projection, including the zero eigenspace. -/
def nonnegativeProjection (A : H →L[ℂ] H) : H →L[ℂ] H := (A⁻).ker.starProjection

/-- The sign of a selfadjoint operator, with sign zero equal to one. The
kernel projection construction works without a finite-dimensional assumption. -/
def operatorSign (A : H →L[ℂ] H) : H →L[ℂ] H := 2*nonnegativeProjection A-1

/-- The nonnegative spectral projection is selfadjoint. -/
theorem nonnegativeProjection_star (A : H →L[ℂ] H) :
    star (nonnegativeProjection A) = nonnegativeProjection A :=
  (isSelfAdjoint_starProjection _).star_eq

/-- The nonnegative spectral projection is idempotent. -/
theorem nonnegativeProjection_sq (A : H →L[ℂ] H) :
    nonnegativeProjection A*nonnegativeProjection A = nonnegativeProjection A :=
  Submodule.isIdempotentElem_starProjection _

/-- The negative part vanishes on the range of the nonnegative spectral projection. -/
theorem negPart_projection (A : H →L[ℂ] H) : A⁻*nonnegativeProjection A = 0 := by
  ext v
  exact (Submodule.starProjection_apply_mem (A⁻).ker v : _)

/-- The nonnegative spectral projection annihilates the negative part on the left. -/
theorem projection_negPart (A : H →L[ℂ] H) : nonnegativeProjection A*A⁻ = 0 := by
  have h := congrArg star (negPart_projection A)
  simpa only [star_mul,nonnegativeProjection_star,(CFC.negPart_nonneg A).isSelfAdjoint.star_eq,star_zero] using h

/-- The nonnegative spectral projection fixes the positive part. -/
theorem projection_posPart (A : H →L[ℂ] H) : nonnegativeProjection A*A⁺ = A⁺ := by
  ext v
  apply Submodule.starProjection_eq_self_iff.mpr
  change (A⁻) ((A⁺) v) = 0
  exact congrArg (fun T : H →L[ℂ] H => T v) (CFC.negPart_mul_posPart A)

/-- The operator sign is selfadjoint. -/
theorem operatorSign_star (A : H →L[ℂ] H) : star (operatorSign A) = operatorSign A := by
  simp only [operatorSign,star_sub,star_mul,nonnegativeProjection_star,star_ofNat,star_one]
  noncomm_ring

/-- The operator sign has square equal to the identity. -/
theorem operatorSign_sq (A : H →L[ℂ] H) : operatorSign A*operatorSign A = 1 := by
  dsimp only [operatorSign]
  noncomm_ring [nonnegativeProjection_sq A]

/-- Multiplying a selfadjoint operator on the left by its sign gives its absolute value. -/
theorem operatorSign_mul (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    operatorSign A*A = CFC.abs A := by
  calc
    _ = (2*nonnegativeProjection A-1)*(A⁺-A⁻) := by rw [CFC.posPart_sub_negPart A hA]; rfl
    _ = A⁺+A⁻ := by
      noncomm_ring [projection_negPart A,projection_posPart A]
    _ = _ := CFC.posPart_add_negPart A hA

/-- Multiplying a selfadjoint operator on the right by its sign gives its absolute value. -/
theorem mul_operatorSign (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    A*operatorSign A = CFC.abs A := by
  have h := congrArg star (operatorSign_mul A hA)
  simpa only [star_mul,hA.star_eq,operatorSign_star,(CFC.abs_nonneg A).isSelfAdjoint.star_eq] using h

/-- The operator sign fixes every vector in the kernel of the negative part. -/
theorem operatorSign_zero_vector (A : H →L[ℂ] H) (v : H) (hv : A⁻ v = 0) :
    operatorSign A v = v := by
  have hp : nonnegativeProjection A v = v := Submodule.starProjection_eq_self_iff.mpr hv
  simp [operatorSign,hp,two_smul]

/-- Kernel projections lie in a von Neumann algebra whenever their operator
does. This follows from invariance under every element of the commutant. -/
theorem kernelProjection_mem (M : VonNeumannAlgebra H) (A : H →L[ℂ] H) (hA : A ∈ M) :
    A.ker.starProjection ∈ M := by
  apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
  intro B hB
  rw [Submodule.range_starProjection,Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro v hv
  change A (B v) = 0
  have he := (VonNeumannAlgebra.mem_commutant_iff.mp hB) A hA
  have hev := congrArg (fun T : H →L[ℂ] H => T v) he
  change A (B v) = B (A v) at hev
  rw [hev,show A v = 0 from hv,map_zero]

/-- The negative part of a selfadjoint operator belongs to any containing von Neumann algebra. -/
theorem negPart_mem (M : VonNeumannAlgebra H) (A : H →L[ℂ] H)
    (hA : A ∈ M) (hsa : IsSelfAdjoint A) : A⁻ ∈ M := by
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro B hB
  have h : Commute A B := (VonNeumannAlgebra.mem_commutant_iff.mp hB) A hA
  exact (hsa.commute_cfcₙ h (fun t : ℝ => t⁻)).eq.symm

/-- The sign of a selfadjoint operator belongs to any containing von Neumann algebra. -/
theorem operatorSign_mem (M : VonNeumannAlgebra H) (A : H →L[ℂ] H)
    (hA : A ∈ M) (hsa : IsSelfAdjoint A) : operatorSign A ∈ M := by
  exact sub_mem (mul_mem (natCast_mem _ _) (kernelProjection_mem M _ (negPart_mem M A hA hsa))) (one_mem _)

end PolyCounterexample.OperatorRounding
