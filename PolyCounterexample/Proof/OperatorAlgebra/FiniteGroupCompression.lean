module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteCompression
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

open Matrix
open scoped Matrix.Norms.L2Operator
variable {G H : Type*} [Group G] [Group H] [Fintype H]
local instance finiteGroupCompressionDecEq : DecidableEq H := Classical.decEq H

/-- Finite convolution matrices are invariant under simultaneous right translation. -/
def RightInvariantMatrix (A : Matrix H H ℂ) : Prop :=
  ∀ i j h, A (i*h) (j*h) = A i j

/-- The identity matrix is right invariant. -/
theorem rightInvariantMatrix_one : RightInvariantMatrix (1 : Matrix H H ℂ) := by
  intro i j h
  simp [Matrix.one_apply]

/-- Right-invariant matrices are closed under multiplication. -/
theorem rightInvariantMatrix_mul {A B : Matrix H H ℂ}
    (hA : RightInvariantMatrix A) (hB : RightInvariantMatrix B) :
    RightInvariantMatrix (A*B) := by
  intro i j h
  simp only [Matrix.mul_apply]
  calc
    _ = ∑ k : H, A (i*h) (k*h)*B (k*h) (j*h) :=
      (Equiv.sum_comp (Equiv.mulRight h) (fun k => A (i*h) k*B k (j*h))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      exact congrArg₂ (· * ·) (hA i k h) (hB k j h)

/-- Every word in right-invariant matrices is right invariant. -/
theorem rightInvariantMatrix_word {I : Type*} (A : I → Matrix H H ℂ)
    (hA : ∀ i, RightInvariantMatrix (A i)) (w : List I) :
    RightInvariantMatrix ((w.map A).prod) := by
  induction w with
  | nil => exact rightInvariantMatrix_one
  | cons i w ih => exact rightInvariantMatrix_mul (hA i) ih

/-- The normalized trace of a right-invariant matrix is either constant diagonal entry. -/
theorem rightInvariantMatrix_trace {A : Matrix H H ℂ} (hA : RightInvariantMatrix A) :
    (Fintype.card H : ℂ)⁻¹ * Matrix.trace A = A 1 1 := by
  have hd (i : H) : A i i = A 1 1 := by simpa using hA 1 1 i
  simp only [Matrix.trace,Matrix.diag,hd,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card H ≠ 0)

/-- Compression along a group embedding gives the convolution kernel of the operator. -/
theorem compressionMatrix_convolution (f : H →* G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (hT : T ∈ groupVonNeumann G) (i j : H) :
    compressionMatrix f hf T i j = T (delta 1) (f (i*j⁻¹)) := by
  rw [compressionMatrix_entry]
  change T (delta (f j)) (f i) = _
  rw [groupVonNeumann_delta hT,rightRegular_apply,map_mul,map_inv]

/-- Compression along a group embedding produces a right-invariant matrix. -/
theorem compressionMatrix_rightInvariant (f : H →* G) (hf : Function.Injective f)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (hT : T ∈ groupVonNeumann G) :
    RightInvariantMatrix (compressionMatrix f hf T) := by
  intro i j h
  simp [compressionMatrix_convolution f hf T hT,mul_assoc]

end PolyCounterexample.GroupModel
