module

public import PolyCounterexample.Proof.Normalization.ExpectationDistance
public import PolyCounterexample.Proof.Normalization.FiniteMixing
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis Matrix
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- The linear map sending `X` to the commutator `X * a - a * X`. -/
def rightCommutator (a : CMatrix d) : CMatrix d →ₗ[ℂ] CMatrix d :=
  LinearMap.mulRight ℂ a - LinearMap.mulLeft ℂ a

theorem rightCommutator_apply (a X : CMatrix d) : rightCommutator a X = X * a - a * X := rfl

theorem contraction_commutator_bound (X Y : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    hsNorm (X * Y - Y * X) ≤ 2 * hsNorm Y := by
  have htri := hsNorm_add_le (X * Y) (- (Y * X))
  rw [← sub_eq_add_neg, hsNorm_neg] at htri
  have h1 := (hsNorm_mul_le_left X Y).trans (mul_le_mul_of_nonneg_right hX (hsNorm_nonneg Y))
  have h2 := (hsNorm_mul_le_right Y X).trans (mul_le_mul_of_nonneg_left hX (hsNorm_nonneg Y))
  linarith

theorem conjugated_commutator_norm (W : UnitaryMatrix d) (X a : CMatrix d) :
    hsNorm (matrixUnitaryConjugation W X * a - a * matrixUnitaryConjugation W X) =
      hsNorm (X * matrixUnitaryConjugation W⁻¹ a - matrixUnitaryConjugation W⁻¹ a * X) := by
  have hi : matrixUnitaryConjugation W (matrixUnitaryConjugation W⁻¹ a) = a := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv W⁻¹ a
  calc
    _ = hsNorm (matrixUnitaryConjugation W
        (X * matrixUnitaryConjugation W⁻¹ a - matrixUnitaryConjugation W⁻¹ a * X)) := by
      rw [map_sub, matrixUnitaryConjugation_mul, matrixUnitaryConjugation_mul, hi]
    _ = _ := matrixUnitaryConjugation_hsNorm W _

theorem nearInclusion_commutator_step (A : StarSubalgebra ℂ (CMatrix d)) (W : UnitaryMatrix d)
    {η r : ℝ} (hW : ConjugateNearInclusion A W⁻¹ η)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1)
    (hcomm : ∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 → hsNorm (X * a - a * X) ≤ r)
    (a : CMatrix d) (ha : a ∈ A) (hna : matrixOpNorm a ≤ 1) :
    hsNorm (matrixUnitaryConjugation W X * a - a * matrixUnitaryConjugation W X) ≤ r + 2 * η := by
  let Y := matrixUnitaryConjugation W⁻¹ a
  let Z := matrixTraceProjection A Y
  have hZ : Z ∈ A := matrixTraceProjection_mem A Y
  have hnZ : matrixOpNorm Z ≤ 1 := (matrixTraceProjection_matrixOpNorm_le A Y).trans
    (by simpa only [Y, matrixUnitaryConjugation_matrixOpNorm] using hna)
  have hz := hcomm Z hZ hnZ
  have he : hsNorm (Y - Z) ≤ η := hW a ha hna
  have hc := (contraction_commutator_bound X (Y - Z) hX).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [conjugated_commutator_norm]
  change hsNorm (X * Y - Y * X) ≤ _
  have hid : X * Y - Y * X = (X * Z - Z * X) + (X * (Y - Z) - (Y - Z) * X) := by noncomm_ring
  rw [hid]
  exact (hsNorm_add_le _ _).trans (add_le_add hz hc)

theorem nearInclusion_forward_commutators (A : StarSubalgebra ℂ (CMatrix d)) (V : Fin m → UnitaryMatrix d)
    {η : ℝ} (hη : 0 ≤ η) (hV : ∀ j, ConjugateNearInclusion A (V j)⁻¹ η)
    (z : CMatrix d) (hz : z ∈ starSubalgebraCenter A) (hnz : matrixOpNorm z ≤ 1) (n : ℕ) :
    ∀ a : CMatrix d, a ∈ A → matrixOpNorm a ≤ 1 →
      hsNorm ((forwardAverage V ^ n) z * a - a * (forwardAverage V ^ n) z) ≤ 2 * (n : ℝ) * η := by
  induction n with
  | zero =>
    intro a ha _
    have hc := (mem_starSubalgebraCenter_iff A z).mp hz
    simp only [pow_zero, Module.End.one_apply, ← hc.2 a ha, sub_self, hsNorm_zero,
      Nat.cast_zero, mul_zero, zero_mul, le_refl]
  | succ n ih =>
    intro a ha hna
    let X := (forwardAverage V ^ n) z
    have hnX : matrixOpNorm X ≤ 1 := (forwardAverage_pow_opNorm_le V n z).trans hnz
    have hb := observable_average_bound V (rightCommutator a) X
      (c := 2 * (n : ℝ) * η + 2 * η)
      (by change hsNorm (X * a - a * X) ≤ _; have h := ih a ha hna; linarith)
      (fun j => nearInclusion_commutator_step A (V j) (hV j) X hnX ih a ha hna)
    rw [pow_succ', Module.End.mul_apply]
    change hsNorm (rightCommutator a (forwardAverage V X)) ≤ _
    push_cast
    linarith

theorem center_distance_of_mixing (A : StarSubalgebra ℂ (CMatrix d))
    (V : Fin m → UnitaryMatrix d) (P : CMatrix d →ₗ[ℂ] CMatrix d)
    (n : ℕ) {η e : ℝ} (hη : 0 ≤ η) (hV : ∀ j, ConjugateNearInclusion A (V j)⁻¹ η)
    (hf : matrixMixedNorm (forwardAverage V ^ n - P) ≤ e)
    (hb : matrixMixedNorm (forwardAverage (fun j ↦ (V j)⁻¹) ^ n - P) ≤ e)
    (z : CMatrix d) (hz : z ∈ starSubalgebraCenter A) (hnz : matrixOpNorm z ≤ 1) :
    hsNorm (P z - matrixTraceProjection (starSubalgebraCenter A) (P z)) ≤
      2 * e + 3 * (n : ℝ) * η := by
  let F := (forwardAverage V ^ n) z
  let G := (forwardAverage (fun j => (V j)⁻¹) ^ n) z
  let Pz := P z
  let C := StarSubalgebra.centralizer ℂ (A : Set (CMatrix d))
  have hF : hsNorm (F - Pz) ≤ e := Spectral.mixed_bound_apply _ hf z hnz
  have hG : hsNorm (G - Pz) ≤ e := Spectral.mixed_bound_apply _ hb z hnz
  have hcomm := nearInclusion_forward_commutators A V hη hV z hz hnz n
  have hFC : hsNorm (expectationResidual C F) ≤ 2 * (n : ℝ) * η :=
    matrixCommutantProjection_error_le A F _ (fun W => by
      rw [hsNorm_sub_comm]
      exact hcomm _ W.val.property (matrixOpNorm_unitary_le (matrixSubalgebraUnitary A W)))
  have hGA : hsNorm (expectationResidual A G) ≤ (n : ℝ) * η :=
    nearInclusion_average_power A (fun j => (V j)⁻¹) hη hV z
      ((mem_starSubalgebraCenter_iff A z).mp hz).1 hnz n
  have transport (S : StarSubalgebra ℂ (CMatrix d)) (X : CMatrix d)
      {b : ℝ} (hclose : hsNorm (X - Pz) ≤ e) (hdist : hsNorm (expectationResidual S X) ≤ b) :
      hsNorm (expectationResidual S Pz) ≤ e + b := by
    have hid : expectationResidual S Pz = expectationResidual S (Pz - X) + expectationResidual S X := by
      rw [← map_add, sub_add_cancel]
    have hc := expectationResidual_contract S (Pz - X)
    rw [hsNorm_sub_comm Pz X] at hc
    rw [hid]
    exact (hsNorm_add_le _ _).trans (add_le_add (hc.trans hclose) hdist)
  have h1 := transport C F hF hFC
  have h2 := transport A G hG hGA
  have hcen := center_distance_le A Pz
  change hsNorm (expectationResidual (starSubalgebraCenter A) Pz) ≤ _
  linarith

/-- Combine forward mixing and commutator transport to prove center invariance. -/
theorem center_invariance_estimate : CenterInvarianceEstimate := by
  intro d m _ _ A B V n η e _ hη _ hV hf hb z hz hnz
  exact center_distance_of_mixing A V (matrixTraceProjection B) n hη hV hf hb z hz hnz

end PolyCounterexample.Normalization
