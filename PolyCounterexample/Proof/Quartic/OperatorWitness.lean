module

public import PolyCounterexample.Spec.QuarticOperatorWitness
public import PolyCounterexample.Proof.Quartic.GroupWitness
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

theorem regularAlgebra_mem (p : GroupAlgebra Lambda) : regularAlgebra p ∈ groupVonNeumann Lambda := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simpa using (groupVonNeumann Lambda).zero_mem
  | add p q hp hq =>
    rw [map_add]
    exact (groupVonNeumann Lambda).add_mem hp hq
  | single g c =>
    rw [regularAlgebra_single]
    exact (groupVonNeumann Lambda).smul_mem (leftRegular_mem g) c

theorem regular_realCoordinate (u : GroupAlgebra Lambda) :
    regularAlgebra (realCoordinate u) = realCoordinate (regularAlgebra u) := by
  simp only [realCoordinate,map_smul,map_add,regularAlgebra_star]

theorem regular_imaginaryCoordinate (u : GroupAlgebra Lambda) :
    regularAlgebra (imaginaryCoordinate u) = imaginaryCoordinate (regularAlgebra u) := by
  simp only [imaginaryCoordinate,map_smul,map_sub,regularAlgebra_star]

theorem regular_primitiveCoordinates (ds : Symbol → GroupAlgebra Lambda) (j : Fin 37) :
    regularAlgebra (primitiveCoordinates ds j) = primitiveCoordinates (fun k => regularAlgebra (ds k)) j := by
  fin_cases j
  · exact regular_realCoordinate (ds 0)
  · exact regular_imaginaryCoordinate (ds 0)
  · exact regular_realCoordinate (ds 1)
  · exact regular_imaginaryCoordinate (ds 1)
  · exact regular_realCoordinate (ds 2)
  · exact regular_imaginaryCoordinate (ds 2)
  · exact regular_realCoordinate (ds 3)
  · exact regular_imaginaryCoordinate (ds 3)
  · exact regular_realCoordinate (ds 4)
  · exact regular_imaginaryCoordinate (ds 4)
  · exact regular_realCoordinate (ds 5)
  · exact regular_imaginaryCoordinate (ds 5)
  · exact regular_realCoordinate (ds 6)
  · exact regular_imaginaryCoordinate (ds 6)
  · exact regular_realCoordinate (ds 7)
  · exact regular_imaginaryCoordinate (ds 7)
  · exact regular_realCoordinate (ds 8)
  · exact regular_imaginaryCoordinate (ds 8)
  · exact regular_realCoordinate (ds 9)
  · exact regular_imaginaryCoordinate (ds 9)
  · exact regular_realCoordinate (ds 10)
  · exact regular_imaginaryCoordinate (ds 10)
  · exact regular_realCoordinate (ds 11)
  · exact regular_imaginaryCoordinate (ds 11)
  · exact regular_realCoordinate (ds 12)
  · exact regular_imaginaryCoordinate (ds 12)
  · exact regular_realCoordinate (ds 13)
  · exact regular_imaginaryCoordinate (ds 13)
  · exact regular_realCoordinate (ds 14)
  · exact regular_imaginaryCoordinate (ds 14)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem operator_unitary_norm (u : QuarticOperator) (hu : star u*u = 1) : ‖u‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := u)
  rw [hu] at h
  have hone : ‖(1 : QuarticOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg u]

theorem realCoordinate_norm (u : QuarticOperator) (hu : ‖u‖ ≤ 1) : ‖realCoordinate u‖ ≤ 1 := by
  rw [realCoordinate,norm_smul]
  have hc : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hc]
  have ht := norm_add_le u (star u)
  have hstar : ‖star u‖ = ‖u‖ := norm_star u
  rw [hstar] at ht
  linarith

theorem imaginaryCoordinate_norm (u : QuarticOperator) (hu : ‖u‖ ≤ 1) : ‖imaginaryCoordinate u‖ ≤ 1 := by
  rw [imaginaryCoordinate,norm_smul]
  have hc : ‖(-Complex.I/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hc]
  have ht := norm_sub_le u (star u)
  have hstar : ‖star u‖ = ‖u‖ := norm_star u
  rw [hstar] at ht
  linarith

theorem primitiveCoordinates_norm (ds : Symbol → QuarticOperator) (hd : ∀ k, ‖ds k‖ ≤ 1) (j : Fin 37) :
    ‖primitiveCoordinates ds j‖ ≤ 1 := by
  fin_cases j
  · exact realCoordinate_norm (ds 0) (hd 0)
  · exact imaginaryCoordinate_norm (ds 0) (hd 0)
  · exact realCoordinate_norm (ds 1) (hd 1)
  · exact imaginaryCoordinate_norm (ds 1) (hd 1)
  · exact realCoordinate_norm (ds 2) (hd 2)
  · exact imaginaryCoordinate_norm (ds 2) (hd 2)
  · exact realCoordinate_norm (ds 3) (hd 3)
  · exact imaginaryCoordinate_norm (ds 3) (hd 3)
  · exact realCoordinate_norm (ds 4) (hd 4)
  · exact imaginaryCoordinate_norm (ds 4) (hd 4)
  · exact realCoordinate_norm (ds 5) (hd 5)
  · exact imaginaryCoordinate_norm (ds 5) (hd 5)
  · exact realCoordinate_norm (ds 6) (hd 6)
  · exact imaginaryCoordinate_norm (ds 6) (hd 6)
  · exact realCoordinate_norm (ds 7) (hd 7)
  · exact imaginaryCoordinate_norm (ds 7) (hd 7)
  · exact realCoordinate_norm (ds 8) (hd 8)
  · exact imaginaryCoordinate_norm (ds 8) (hd 8)
  · exact realCoordinate_norm (ds 9) (hd 9)
  · exact imaginaryCoordinate_norm (ds 9) (hd 9)
  · exact realCoordinate_norm (ds 10) (hd 10)
  · exact imaginaryCoordinate_norm (ds 10) (hd 10)
  · exact realCoordinate_norm (ds 11) (hd 11)
  · exact imaginaryCoordinate_norm (ds 11) (hd 11)
  · exact realCoordinate_norm (ds 12) (hd 12)
  · exact imaginaryCoordinate_norm (ds 12) (hd 12)
  · exact realCoordinate_norm (ds 13) (hd 13)
  · exact imaginaryCoordinate_norm (ds 13) (hd 13)
  · exact realCoordinate_norm (ds 14) (hd 14)
  · exact imaginaryCoordinate_norm (ds 14) (hd 14)
  · exact hd 15
  · exact hd 16
  · exact hd 17
  · exact hd 18
  · exact hd 19
  · exact hd 20
  · exact hd 21

theorem operatorTuple37_norm (j : Fin 37) : ‖operatorTuple37 j‖ ≤ 1 := by
  rw [operatorTuple37,groupTuple37,regular_primitiveCoordinates]
  apply primitiveCoordinates_norm
  intro k
  apply operator_unitary_norm
  rw [← regularAlgebra_star,← map_mul,(groupDictionary_unitary k).1,map_one]

theorem operatorTuple37_selfadjoint (j : Fin 37) : IsSelfAdjoint (operatorTuple37 j) := by
  change star (regularAlgebra (groupTuple37 j)) = regularAlgebra (groupTuple37 j)
  rw [← regularAlgebra_star,groupTuple37_selfadjoint]

theorem regular_evalGaussian (p : Polynomial37) :
    regularAlgebra (evalGaussian groupTuple37 p) = evalGaussian operatorTuple37 p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    rw [evalGaussian_single,evalGaussian_single,map_smul]
    exact congrArg (fun a : QuarticOperator => (c : ℂ) • a)
      (FreeMonoid.hom_map_lift regularAlgebra.toMonoidHom groupTuple37 w)

theorem fFlat_operator_negative : regularTrace (evalGaussian operatorTuple37 fFlat) = -1 := by
  rw [← regular_evalGaussian,regularTrace_algebra,fFlat_group_negative]

theorem fFour_operator_negative : regularTrace (evalGaussian operatorTuple37 fFour) = -1 := by
  rw [← regular_evalGaussian,regularTrace_algebra,fFour_group_negative]

/-- Combine the group and operator constructions into the full negative quartic witness. -/
theorem quartic_negative : QuarticNegative := by
  refine ⟨quartic_group_negative,fun j => ?_,fFlat_operator_negative,fFour_operator_negative⟩
  exact ⟨regularAlgebra_mem _,operatorTuple37_selfadjoint j,operatorTuple37_norm j⟩

end PolyCounterexample.Quartic
