module

public import PolyCounterexample.Spec.QuarticWitness
public import PolyCounterexample.Proof.Quartic.Collection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open GroupModel

theorem groupUnit_unitary (g : Lambda) :
    star (groupUnit g)*groupUnit g = 1 ∧ groupUnit g*star (groupUnit g) = 1 := by
  simp only [star_groupUnit,← groupUnit.map_mul,inv_mul_cancel,mul_inv_cancel,groupUnit.map_one,and_self]

theorem groupZ_fifth : groupZ^5 = 1 := by
  rw [groupZ,← map_pow,sixEvaluation_z,← map_pow,zGamma_fifth,map_one,map_one]

theorem groupWords_symmetry (j : Symbol) (hj : 15 ≤ j.val) :
    sixEvaluation (groupWords j)*sixEvaluation (groupWords j) = 1 := by
  fin_cases j <;> norm_num only [Fin.val_mk] at hj
  all_goals try omega
  · exact lambdaQ_square
  · change sixEvaluation Readout.v*sixEvaluation Readout.v = 1
    rw [sixEvaluation_v,← map_mul,enlargedV_square,map_one]
  · change sixEvaluation Readout.ell*sixEvaluation Readout.ell = 1
    rw [sixEvaluation_ell,← map_mul,ellGamma_square,map_one]
  · exact lambdaS_square
  · change sixEvaluation 1*sixEvaluation 1 = 1
    simp
  · change sixEvaluation Readout.W*sixEvaluation Readout.W = 1
    simp only [Readout.W,map_mul,sixEvaluation_star]
    have hv : sixEvaluation Readout.v*sixEvaluation Readout.v = 1 := by
      rw [sixEvaluation_v,← map_mul,enlargedV_square,map_one]
    calc
      _ = sixEvaluation Readout.a*(sixEvaluation Readout.v*sixEvaluation Readout.v)*(sixEvaluation Readout.a)⁻¹ := by group
      _ = 1 := by rw [hv,mul_one,mul_inv_cancel]
  · change sixEvaluation (Readout.q*Readout.s*Readout.q)*sixEvaluation (Readout.q*Readout.s*Readout.q) = 1
    simp only [map_mul,sixEvaluation_q,sixEvaluation_s]
    calc
      _ = lambdaQ*lambdaS*(lambdaQ*lambdaQ)*lambdaS*lambdaQ := by group
      _ = lambdaQ*(lambdaS*lambdaS)*lambdaQ := by rw [lambdaQ_square]; group
      _ = 1 := by rw [lambdaS_square,mul_one,lambdaQ_square]

theorem groupDictionary_selfadjoint (j : Symbol) (hj : 15 ≤ j.val) :
    star (groupDictionary j) = groupDictionary j := by
  unfold groupDictionary
  split
  · exact fifthSymmetry_star (groupUnit_unitary _).1 groupZ_fifth
  · exact groupUnit_selfadjoint (groupWords_symmetry j hj)

theorem groupDictionary_unitary (j : Symbol) :
    star (groupDictionary j)*groupDictionary j = 1 ∧ groupDictionary j*star (groupDictionary j) = 1 := by
  unfold groupDictionary
  split
  · have hs : star (fifthSymmetry groupZ) = fifthSymmetry groupZ :=
      fifthSymmetry_star (groupUnit_unitary _).1 groupZ_fifth
    have hp := fifthSymmetry_square groupZ_fifth
    constructor <;> simpa only [hs,pow_two] using hp
  · exact groupUnit_unitary _

def noSelector : ShortWord → Prop
  | .one l => l.1 ≠ D.sz
  | .two a b => a.1 ≠ D.sz ∧ b.1 ≠ D.sz

instance (w : ShortWord) : Decidable (noSelector w) := by cases w <;> unfold noSelector <;> infer_instance

theorem equations_noSelector : ∀ LR ∈ quadraticEquations, noSelector LR.1 ∧ noSelector LR.2 := by decide

theorem groupDictionary_letter (l : Letter) (hl : l.1 ≠ D.sz) :
    letterValue groupDictionary l = groupUnit (groupLetterValue l) := by
  simp only [letterValue,groupDictionary,ite_eq_right hl,groupLetterValue]
  split <;> simp only [star_groupUnit]

theorem groupDictionary_short (w : ShortWord) (hw : noSelector w) :
    shortValue groupDictionary w = groupUnit (groupShortValue w) := by
  cases w with
  | one l => exact groupDictionary_letter l hw
  | two a b =>
    simp only [noSelector] at hw
    simp only [shortValue,groupShortValue,groupDictionary_letter a hw.1,groupDictionary_letter b hw.2,map_mul]

theorem groupDictionary_equations : ∀ LR ∈ quadraticEquations,
    shortValue groupDictionary LR.1 = shortValue groupDictionary LR.2 := by
  intro LR hLR
  obtain ⟨hL,hR⟩ := equations_noSelector LR hLR
  rw [groupDictionary_short _ hL,groupDictionary_short _ hR,group_quadratic_equations LR hLR]

theorem groupDictionary_selector : unitarySelector (groupDictionary D.z) (groupDictionary D.sz) = 0 := by
  change unitarySelector groupZ (fifthSymmetry groupZ) = 0
  exact fifthSymmetry_selector (groupUnit_unitary _).1 groupZ_fifth

theorem groupTuple37_selfadjoint : ∀ j, star (groupTuple37 j) = groupTuple37 j :=
  primitiveCoordinates_selfadjoint groupDictionary groupDictionary_selfadjoint

theorem groupTuple37_q14_zero : evalGaussian groupTuple37 q14 = 0 :=
  evalGaussian_q14_zero groupDictionary groupDictionary_selfadjoint groupDictionary_unitary
    groupDictionary_equations groupDictionary_selector

theorem groupTuple37_signal : evalGaussian groupTuple37 quarticSignal = groupUnit lambdaSignal := by
  simp only [quarticSignal,map_mul,evalGaussian_star _ groupTuple37_selfadjoint]
  change star (evalGaussian (primitiveCoordinates groupDictionary) (dictionary D.z2))*
      evalGaussian (primitiveCoordinates groupDictionary) (dictionary D.W)*
      evalGaussian (primitiveCoordinates groupDictionary) (dictionary D.z2)*
      evalGaussian (primitiveCoordinates groupDictionary) (dictionary D.W) = _
  rw [primitiveCoordinates_dictionary,primitiveCoordinates_dictionary]
  change star (groupUnit (sixEvaluation Readout.z2))*groupUnit (sixEvaluation Readout.W)*
    groupUnit (sixEvaluation Readout.z2)*groupUnit (sixEvaluation Readout.W) = _
  rw [star_groupUnit,← groupUnit.map_mul,← groupUnit.map_mul,← groupUnit.map_mul]
  apply congrArg groupUnit
  rw [← sixEvaluation_signal]
  simp only [Readout.signal,map_mul,sixEvaluation_star]

theorem fFlat_group_negative : groupTrace (evalGaussian groupTuple37 fFlat) = -1 := by
  rw [fFlat,flatPolynomial,map_add,map_add,map_add,map_zsmul,groupTuple37_q14_zero,
    smul_zero,add_zero,groupTuple37_signal,evalGaussian_star _ groupTuple37_selfadjoint,groupTuple37_signal]
  simp only [map_neg,map_one,groupTrace_add,groupTrace_neg,groupTrace_one,groupTrace_star,
    groupTrace_groupUnit lambdaSignal_ne_one,star_zero,add_zero]

theorem fFour_group_negative : groupTrace (evalGaussian groupTuple37 fFour) = -1 := by
  have h := evalGaussian_trace_cyclic groupTuple37 groupTraceLinear groupTrace_mul_comm fFour_cyclic
  change groupTrace (evalGaussian groupTuple37 fFlat) = groupTrace (evalGaussian groupTuple37 fFour) at h
  rw [← h,fFlat_group_negative]

/-- The explicit group tuple makes both quartic witnesses negative and annihilates `q14`. -/
theorem quartic_group_negative : QuarticGroupNegative :=
  ⟨groupTuple37_selfadjoint,groupTuple37_q14_zero,fFlat_group_negative,fFour_group_negative⟩

end PolyCounterexample.Quartic
