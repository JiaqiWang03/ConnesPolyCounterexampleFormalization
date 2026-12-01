module

public import PolyCounterexample.Spec.FactorWitness
public import PolyCounterexample.Proof.OperatorAlgebra.GroupInclusion
public import PolyCounterexample.Proof.OperatorAlgebra.LambdaFactor
public import PolyCounterexample.Proof.Quartic.GroupWitness
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel
set_option maxRecDepth 4096

theorem factorDictionary_selfadjoint (u : Symbol) (hu : 15 ≤ u.val) :
    star (factorDictionary u) = factorDictionary u := by
  rw [factorDictionary,← groupRegularAlong_star,groupDictionary_selfadjoint u hu]

theorem factor_unitary_norm (u : FactorOperator) (hu : star u*u = 1) : ‖u‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := u)
  rw [hu] at h
  have hone : ‖(1 : FactorOperator)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg u]

theorem factorDictionary_norm (u : Symbol) : ‖factorDictionary u‖ ≤ 1 := by
  apply factor_unitary_norm
  rw [factorDictionary,← groupRegularAlong_star,← map_mul,(groupDictionary_unitary u).1,map_one]

theorem factor_realCoordinate (u : GroupAlgebra Lambda) :
    groupRegularAlong lambdaToFactor (realCoordinate u) =
      realCoordinate (groupRegularAlong lambdaToFactor u) := by
  simp only [realCoordinate,map_smul,map_add,groupRegularAlong_star]

theorem factor_imaginaryCoordinate (u : GroupAlgebra Lambda) :
    groupRegularAlong lambdaToFactor (imaginaryCoordinate u) =
      imaginaryCoordinate (groupRegularAlong lambdaToFactor u) := by
  simp only [imaginaryCoordinate,map_smul,map_sub,groupRegularAlong_star]

set_option maxHeartbeats 2000000 in
theorem factorTuple37_coordinates (j : Fin 37) :
    factorTuple37 j = primitiveCoordinates factorDictionary j := by
  fin_cases j
  · exact factor_realCoordinate (groupDictionary 0)
  · exact factor_imaginaryCoordinate (groupDictionary 0)
  · exact factor_realCoordinate (groupDictionary 1)
  · exact factor_imaginaryCoordinate (groupDictionary 1)
  · exact factor_realCoordinate (groupDictionary 2)
  · exact factor_imaginaryCoordinate (groupDictionary 2)
  · exact factor_realCoordinate (groupDictionary 3)
  · exact factor_imaginaryCoordinate (groupDictionary 3)
  · exact factor_realCoordinate (groupDictionary 4)
  · exact factor_imaginaryCoordinate (groupDictionary 4)
  · exact factor_realCoordinate (groupDictionary 5)
  · exact factor_imaginaryCoordinate (groupDictionary 5)
  · exact factor_realCoordinate (groupDictionary 6)
  · exact factor_imaginaryCoordinate (groupDictionary 6)
  · exact factor_realCoordinate (groupDictionary 7)
  · exact factor_imaginaryCoordinate (groupDictionary 7)
  · exact factor_realCoordinate (groupDictionary 8)
  · exact factor_imaginaryCoordinate (groupDictionary 8)
  · exact factor_realCoordinate (groupDictionary 9)
  · exact factor_imaginaryCoordinate (groupDictionary 9)
  · exact factor_realCoordinate (groupDictionary 10)
  · exact factor_imaginaryCoordinate (groupDictionary 10)
  · exact factor_realCoordinate (groupDictionary 11)
  · exact factor_imaginaryCoordinate (groupDictionary 11)
  · exact factor_realCoordinate (groupDictionary 12)
  · exact factor_imaginaryCoordinate (groupDictionary 12)
  · exact factor_realCoordinate (groupDictionary 13)
  · exact factor_imaginaryCoordinate (groupDictionary 13)
  · exact factor_realCoordinate (groupDictionary 14)
  · exact factor_imaginaryCoordinate (groupDictionary 14)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem factor_realCoordinate_norm (u : FactorOperator) (hu : ‖u‖ ≤ 1) : ‖realCoordinate u‖ ≤ 1 := by
  rw [realCoordinate,norm_smul]
  have hc : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hc]
  have ht := norm_add_le u (star u)
  have hstar : ‖star u‖ = ‖u‖ := norm_star u
  rw [hstar] at ht
  linarith

theorem factor_imaginaryCoordinate_norm (u : FactorOperator) (hu : ‖u‖ ≤ 1) :
    ‖imaginaryCoordinate u‖ ≤ 1 := by
  rw [imaginaryCoordinate,norm_smul]
  have hc : ‖(-Complex.I/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hc]
  have ht := norm_sub_le u (star u)
  have hstar : ‖star u‖ = ‖u‖ := norm_star u
  rw [hstar] at ht
  linarith

set_option maxHeartbeats 2000000 in
theorem factorTuple37_norm (j : Fin 37) : ‖factorTuple37 j‖ ≤ 1 := by
  rw [factorTuple37_coordinates]
  fin_cases j
  · exact factor_realCoordinate_norm (factorDictionary 0) (factorDictionary_norm 0)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 0) (factorDictionary_norm 0)
  · exact factor_realCoordinate_norm (factorDictionary 1) (factorDictionary_norm 1)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 1) (factorDictionary_norm 1)
  · exact factor_realCoordinate_norm (factorDictionary 2) (factorDictionary_norm 2)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 2) (factorDictionary_norm 2)
  · exact factor_realCoordinate_norm (factorDictionary 3) (factorDictionary_norm 3)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 3) (factorDictionary_norm 3)
  · exact factor_realCoordinate_norm (factorDictionary 4) (factorDictionary_norm 4)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 4) (factorDictionary_norm 4)
  · exact factor_realCoordinate_norm (factorDictionary 5) (factorDictionary_norm 5)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 5) (factorDictionary_norm 5)
  · exact factor_realCoordinate_norm (factorDictionary 6) (factorDictionary_norm 6)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 6) (factorDictionary_norm 6)
  · exact factor_realCoordinate_norm (factorDictionary 7) (factorDictionary_norm 7)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 7) (factorDictionary_norm 7)
  · exact factor_realCoordinate_norm (factorDictionary 8) (factorDictionary_norm 8)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 8) (factorDictionary_norm 8)
  · exact factor_realCoordinate_norm (factorDictionary 9) (factorDictionary_norm 9)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 9) (factorDictionary_norm 9)
  · exact factor_realCoordinate_norm (factorDictionary 10) (factorDictionary_norm 10)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 10) (factorDictionary_norm 10)
  · exact factor_realCoordinate_norm (factorDictionary 11) (factorDictionary_norm 11)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 11) (factorDictionary_norm 11)
  · exact factor_realCoordinate_norm (factorDictionary 12) (factorDictionary_norm 12)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 12) (factorDictionary_norm 12)
  · exact factor_realCoordinate_norm (factorDictionary 13) (factorDictionary_norm 13)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 13) (factorDictionary_norm 13)
  · exact factor_realCoordinate_norm (factorDictionary 14) (factorDictionary_norm 14)
  · exact factor_imaginaryCoordinate_norm (factorDictionary 14) (factorDictionary_norm 14)
  · exact factorDictionary_norm 15
  · exact factorDictionary_norm 16
  · exact factorDictionary_norm 17
  · exact factorDictionary_norm 18
  · exact factorDictionary_norm 19
  · exact factorDictionary_norm 20
  · exact factorDictionary_norm 21

theorem factorTuple37_selfadjoint (j : Fin 37) : IsSelfAdjoint (factorTuple37 j) := by
  change star (groupRegularAlong lambdaToFactor (groupTuple37 j)) = _
  rw [← groupRegularAlong_star,groupTuple37_selfadjoint]
  rfl

theorem factor_evalGaussian (p : Polynomial37) :
    groupRegularAlong lambdaToFactor (evalGaussian groupTuple37 p) = evalGaussian factorTuple37 p := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add,hp,hq]
  | single w c =>
    rw [evalGaussian_single,evalGaussian_single,map_smul]
    exact congrArg (fun a : FactorOperator => (c : ℂ) • a)
      (FreeMonoid.hom_map_lift (groupRegularAlong lambdaToFactor).toMonoidHom groupTuple37 w)

theorem factor_fFlat_negative : regularTrace (evalGaussian factorTuple37 fFlat) = -1 := by
  rw [← factor_evalGaussian,groupRegularAlong_trace _ lambdaToFactor_injective,fFlat_group_negative]

theorem factor_fFour_negative : regularTrace (evalGaussian factorTuple37 fFour) = -1 := by
  rw [← factor_evalGaussian,groupRegularAlong_trace _ lambdaToFactor_injective,fFour_group_negative]

/-- Transport the negative quartic witnesses to the factor representation. -/
theorem factor_quartic_negative : FactorQuarticNegative :=
  ⟨fun j => ⟨groupRegularAlong_mem _ _,factorTuple37_selfadjoint j,factorTuple37_norm j⟩,
    factor_fFlat_negative,factor_fFour_negative⟩

end PolyCounterexample.Quartic
