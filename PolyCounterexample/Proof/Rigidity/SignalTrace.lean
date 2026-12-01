module

public import PolyCounterexample.Proof.Rigidity.LiteralRelationRecovery
public import PolyCounterexample.Proof.Rigidity.CorrectedTuple
public import ThomGame.Analysis.MatrixChannelEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis
local notation "τ" => ThomGame.Analysis.normalizedTrace

/-- The literal signal word is the reflected product used in the reflection estimate. -/
theorem literal_signal_dictionary {d : ℕ} (S : Fin 6 → UnitaryMatrix d)
    (hS : ∀ j, S j*S j = 1) :
    let a := S 1*S 2
    let t := S 3*S 5
    let z := S 4*S 5
    let h := (t^2)*z*(t^2)⁻¹
    let W := a*(t^3)*a⁻¹
    FreeMonoid.lift S omega = h⁻¹*W*h*W := by
  dsimp only
  rw [← eval_signal S hS]
  have hstar := Rigidity.symmetry_unitary_star S hS
  have hx2 : FreeMonoid.lift S X2 = S 1 := by change FreeMonoid.lift S (FreeMonoid.of (1 : Fin 6)) = _; simp
  have hx3 : FreeMonoid.lift S X3 = S 2 := by change FreeMonoid.lift S (FreeMonoid.of (2 : Fin 6)) = _; simp
  have hx4 : FreeMonoid.lift S X4 = S 3 := by change FreeMonoid.lift S (FreeMonoid.of (3 : Fin 6)) = _; simp
  have hx5 : FreeMonoid.lift S X5 = S 4 := by change FreeMonoid.lift S (FreeMonoid.of (4 : Fin 6)) = _; simp
  have hx6 : FreeMonoid.lift S X6 = S 5 := by change FreeMonoid.lift S (FreeMonoid.of (5 : Fin 6)) = _; simp
  simp [Readout.signal, Readout.z2, Readout.W, Readout.a, Readout.r, Readout.t, Readout.z, Readout.v,
    eval_word_star S hstar, hx2, hx3, hx4, hx5, hx6, Unitary.star_eq_inv, ← inv_pow, mul_assoc] <;> group

/-- The exact relation between the signal trace and reflection commutator. -/
theorem unitary_signal_trace {d : ℕ} [NeZero d] (H W : UnitaryMatrix d) (hW : W*W = 1) :
    -1+2*(τ (H⁻¹*W*H*W).val).re = 1-hsNorm (H.val*W.val-W.val*H.val)^2 := by
  have hWi : W⁻¹ = W := (eq_inv_of_mul_eq_one_left hW).symm
  have hWs : star W.val = W.val := congrArg Subtype.val hWi
  have hn (U : UnitaryMatrix d) : hsNorm U.val = 1 := by
    simpa only [mul_one, hsNorm_one] using hsNorm_unitary_mul U 1
  have he := hsNorm_sub_sq (H.val*W.val) (W.val*H.val)
  have hnorm1 : hsNorm (H.val*W.val) = 1 := hn (H*W)
  have hnorm2 : hsNorm (W.val*H.val) = 1 := hn (W*H)
  rw [hnorm1, hnorm2, star_mul, hWs] at he
  have ht : τ ((W.val*star H.val)*(W.val*H.val)) = τ (H⁻¹*W*H*W).val := by
    rw [mul_assoc W.val, ThomGame.Analysis.normalizedTrace_mul_comm W.val]
    congr 1
    change (star H.val*(W.val*H.val))*W.val = ((star H.val*W.val)*H.val)*W.val
    simp only [mul_assoc]
  rw [ht] at he
  linarith

/-- Entrywise perturbation gives a quantitative lower bound for the signal trace. -/
theorem signal_perturb_lower {d : ℕ} [NeZero d] (A B : Fin 6 → CMatrix d)
    (hA : ∀ j, matrixOpNorm (A j) ≤ 1) (hB : ∀ j, matrixOpNorm (B j) ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) (hdist : ∀ j, hsNorm (A j-B j) ≤ η) :
    -1+2*(τ (evalWord B omega)).re-72*η ≤ -1+2*(τ (evalWord A omega)).re := by
  have hd := evalWord_perturb A B hA hB hη hdist omega
  change hsNorm (evalWord A omega-evalWord B omega) ≤ (omega.length:ℝ)*η at hd
  rw [omega_length] at hd
  norm_num only [Nat.cast_ofNat] at hd
  have ht := (Complex.re_le_norm (τ (evalWord B omega-evalWord A omega))).trans
    (norm_normalizedTrace_le_hsNorm _)
  rw [ThomGame.Analysis.normalizedTrace_sub, Complex.sub_re, hsNorm_sub_comm] at ht
  linarith

end PolyCounterexample.Rounding
