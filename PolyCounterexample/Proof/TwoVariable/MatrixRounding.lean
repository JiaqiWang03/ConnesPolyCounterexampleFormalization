module

public import PolyCounterexample.Spec.TwoVariableEvaluation
public import PolyCounterexample.Proof.Algebra.RationalEvaluation
public import PolyCounterexample.Proof.TwoVariable.ScalarRounding
public import PolyCounterexample.Proof.Quartic.SignRounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
variable {d : ℕ} {A : CMatrix d}

/-- Pair evaluation of the first coordinate returns the first input. -/
@[simp] theorem evalPair_X (A B : CMatrix d) : evalPair A B X = A := by
  simp [evalPair,X]

/-- Pair evaluation of the second coordinate returns the second input. -/
@[simp] theorem evalPair_Y (A B : CMatrix d) : evalPair A B Y = B := by
  simp [evalPair,Y]

/-- Pair evaluation of `chi` is the scalar polynomial `scalarChi` evaluated at the first input. -/
theorem evalPair_chi (A B : CMatrix d) :
    evalPair A B chi = (4:ℝ) • A*((4:ℝ) • A-1)*((4:ℝ) • A-2)*((4:ℝ) • A-3) := by
  simp only [chi,map_mul,map_sub,map_smul,map_one,map_ofNat,evalPair_X]
  norm_cast

/-- Pair evaluation of `corner` is the scalar polynomial `scalarCorner` evaluated at the first
input. -/
theorem evalPair_corner (A B : CMatrix d) :
    evalPair A B corner = (-1/6:ℝ) • (((4:ℝ) • A-1)*((4:ℝ) • A-2)*((4:ℝ) • A-3)) := by
  simp only [corner,map_mul,map_sub,map_smul,map_one,map_ofNat,evalPair_X]
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  norm_num

/-- Continuous functional calculus computes `scalarChi` from pair evaluation of `chi`. -/
theorem cfc_scalarChi (hA : Matrix.IsHermitian A) :
    cfc scalarChi A = (4:ℝ) • A*((4:ℝ) • A-1)*((4:ℝ) • A-2)*((4:ℝ) • A-3) := by
  have ha := hA.isSelfAdjoint
  change cfc (fun t : ℝ => 4*t*(4*t-1)*(4*t-2)*(4*t-3)) A = _
  rw [cfc_mul _ _ A,cfc_mul _ _ A,cfc_mul _ _ A,
    cfc_sub _ _ A,cfc_sub _ _ A,cfc_sub _ _ A]
  simp only [cfc_const_mul_id _ A ha,cfc_const _ A ha,map_ofNat]
  norm_num

/-- Continuous functional calculus computes `scalarCorner` from pair evaluation of `corner`. -/
theorem cfc_scalarCorner (hA : Matrix.IsHermitian A) :
    cfc scalarCorner A = (-1/6:ℝ) • (((4:ℝ) • A-1)*((4:ℝ) • A-2)*((4:ℝ) • A-3)) := by
  have ha := hA.isSelfAdjoint
  change cfc (fun t : ℝ => -(1/6)*((4*t-1)*(4*t-2)*(4*t-3))) A = _
  rw [cfc_const_mul _ _ A,cfc_mul _ _ A,cfc_mul _ _ A,
    cfc_sub _ _ A,cfc_sub _ _ A,cfc_sub _ _ A]
  simp only [cfc_const_mul_id _ A ha,cfc_const _ A ha,map_ofNat]
  norm_num

/-- Rounds a selfadjoint matrix by continuous functional calculus using `scalarRound`. -/
def roundMatrix (A : CMatrix d) : CMatrix d := cfc scalarRound A

/-- The rounded matrix is selfadjoint. -/
theorem roundMatrix_selfadjoint (A : CMatrix d) : star (roundMatrix A) = roundMatrix A :=
  IsSelfAdjoint.cfc.star_eq

/-- The rounded matrix is a contraction. -/
theorem roundMatrix_contraction (A : CMatrix d) : matrixOpNorm (roundMatrix A) ≤ 1 :=
  norm_cfc_le (by norm_num) (fun t _ => by simpa only [Real.norm_eq_abs] using scalarRound_abs_le t)

/-- Rounding makes the polynomial `chi` vanish. -/
theorem roundMatrix_chi_zero (hA : Matrix.IsHermitian A) (B : CMatrix d) :
    evalPair (roundMatrix A) B chi = 0 := by
  rw [evalPair_chi,← cfc_scalarChi (show Matrix.IsHermitian (roundMatrix A) from IsSelfAdjoint.cfc.isHermitian)]
  change cfc scalarChi (cfc scalarRound A) = 0
  rw [← cfc_comp scalarChi scalarRound A hA.isSelfAdjoint
    ((A.finite_real_spectrum.image scalarRound).continuousOn _)
    (A.finite_real_spectrum.continuousOn _)]
  have he : scalarChi ∘ scalarRound = fun _ : ℝ => 0 := funext scalarChi_round
  rw [he,cfc_const_zero]

/-- Bounds the normalized trace error caused by matrix rounding. -/
theorem roundMatrix_error [NeZero d] (hA : Matrix.IsHermitian A) (B : CMatrix d) :
    hsNorm (A-roundMatrix A) ≤ 2*hsNorm (evalPair A B chi) := by
  have h := Quartic.hsNorm_cfc_le_of_abs_le hA (fun t => t-scalarRound t)
    (fun t => 2*scalarChi t) (fun t => by simpa only [abs_mul,show |(2:ℝ)|=2 by norm_num] using scalarRound_error t)
  rw [cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ A hA.isSelfAdjoint,cfc_const_mul _ _ A (A.finite_real_spectrum.continuousOn _)] at h
  have hs : hsNorm ((2:ℝ) • cfc scalarChi A) = 2*hsNorm (cfc scalarChi A) := by
    rw [← IsScalarTower.algebraMap_smul ℂ (2:ℝ),hsNorm_smul]
    norm_num
  rw [hs,cfc_scalarChi hA,← evalPair_chi A B] at h
  exact h

/-- At an exact zero of `chi`, the corner evaluation is a projection. -/
theorem exact_corner_projection (hA : Matrix.IsHermitian A) (B : CMatrix d)
    (hχ : evalPair A B chi = 0) : IsStarProjection (evalPair A B corner) := by
  rw [evalPair_corner,← cfc_scalarCorner hA]
  have hzero : cfc scalarChi A = cfc (fun _ : ℝ => 0) A := by
    rw [cfc_scalarChi hA,← evalPair_chi A B,hχ,cfc_const_zero]
  have hvals : ∀ t ∈ spectrum ℝ A, scalarChi t = 0 :=
    eqOn_of_cfc_eq_cfc hzero (A.finite_real_spectrum.continuousOn _)
      (A.finite_real_spectrum.continuousOn _) hA.isSelfAdjoint
  rw [isStarProjection_iff']
  refine ⟨?_,IsSelfAdjoint.cfc⟩
  rw [← cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro t ht
  rcases scalarCorner_projection (hvals t ht) with h | h <;> simp [h]

end PolyCounterexample.TwoVariable
