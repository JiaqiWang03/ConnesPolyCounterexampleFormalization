module

public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionConclusion
public import PolyCounterexample.Proof.Spectral.BlueprintReconstructionSyncBudgets
public import PolyCounterexample.Proof.Spectral.BlueprintExpandingBlocks

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis RigidityParameters
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private theorem sync_tolerance (q : ℕ) :
    blueprintReconstructionTolerance q ≤ reconstructionGamma (reconstructionSyncPrecision q)^1024 := by
  let p := reconstructionSyncPrecision q
  have hn : 2^10 * reconstructionScale p ≤ 2^(32*(q+20)) := by
    rw [reconstructionScale, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [p,reconstructionSyncPrecision]; omega)
  rw [blueprintReconstructionTolerance, reconstructionGamma_pow_eq_rpow,
    ← Real.rpow_natCast (2:ℝ), ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h := neg_le_neg (Nat.cast_le.mpr hn : ((2^10 * reconstructionScale p : ℕ):ℝ) ≤ _)
  rw [Nat.cast_mul, ← neg_mul, show (2^10:ℕ) = 1024 by decide] at h
  exact h

private theorem sync_filter {d : ℕ} [NeZero d] (U : Fin 375 → UnitaryMatrix d)
    (L : ℕ) (hL : 1 ≤ L) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hin : MatrixSpectralInput U (1/96) r)
    (hs : (1 - (1/96:ℝ))^L + 96*r ≤ b^2) (ht : 192*(L:ℝ)*r ≤ b^2) :
    ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - (matrixLazyMarkov U ^ L) X) ≤
        Real.sqrt 192 * Real.sqrt (matrixMarkovEnergy U X) + b ∧
      Real.sqrt (matrixMarkovEnergy U ((matrixLazyMarkov U ^ L) X)) ≤ b := by
  intro X hX
  refine ⟨(original_markov_displacement U L r hr hin X hX).trans
    (add_le_add le_rfl (Real.sqrt_le_iff.mpr ⟨hb,ht⟩)), ?_⟩
  have h := ((blueprint_energy_iteration d 375 U (1/96) r (by norm_num) (by norm_num)
    hr hin X hX).2 L hL).1
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (Real.sqrt_nonneg _), show r / (1 / 96) = 96*r by ring] at h'
  exact h'.trans (Real.sqrt_le_iff.mpr ⟨hb,hs⟩)

private theorem sync_blocks {d : ℕ} [NeZero d] (q : ℕ) (U : Fin 375 → UnitaryMatrix d)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ blueprintReconstructionTolerance q)
    (hin : MatrixSpectralInput U (1/96) (2^80*ε)) :
    ∃ V : Fin (375+375) → UnitaryMatrix d,
      Nonempty (MatrixScalarGapPartition V ((2:ℝ)^44)⁻¹) ∧
      ∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2 ≤ 2^83 * reconstructionSyncT q^4 := by
  let p := reconstructionSyncPrecision q
  let L := reconstructionTime p
  let g := reconstructionGamma p
  obtain ⟨hr,hd,ht⟩ := reconstructionSync_root_filter_budgets q (hsmall.trans (sync_tolerance q))
  have hL : 1 ≤ L := Nat.mul_pos (by decide : 0 < 96*2^16) (reconstructionScale_pos p)
  have hg : 0 ≤ g := (reconstructionGamma_pos p).le
  have hg1 : g^256 ≤ 1/97 := by
    calc
      _ ≤ g^1 := reconstructionGamma_pow_antitone p (by decide)
      _ ≤ _ := by rw [pow_one]; exact (reconstructionGamma_small p).trans (by norm_num)
  have hg2 : 97*g^512 ≤ g^256 := by
    calc
      _ = (97*g^256)*g^256 := by rw [mul_assoc, ← pow_add]
      _ ≤ 1*g^256 := mul_le_mul_of_nonneg_right (by linarith only [hg1]) (pow_nonneg hg _)
      _ = _ := one_mul _
  have hs : (1 - (1/96:ℝ))^L + 96*(2^80*ε) ≤ (g^128)^2 := by
    rw [← pow_mul]
    exact (add_le_add hd (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 96))).trans
      ((by ring : g^512 + 96*g^512 = 97*g^512).le.trans hg2)
  exact blueprint_expanding_blocks d U (reconstructionT p) (reconstructionT_pos p)
    (reconstructionT_le_two_pow_neg71 p (reconstructionSyncPrecision_pos q))
    (matrixLazyMarkov U ^ L) (matrixLazyMarkov_pow_one U L)
    (matrixLazyMarkov_pow_nonneg U L) (matrixLazyMarkov_pow_trace U L)
    (sync_filter U L hL _ (g^128) (mul_nonneg (by positivity) hε) (pow_nonneg hg _) hin hs
      (by rw [← pow_mul]; exact ht))

/-- Theorem 3.5 at every positive precision, with the closed manuscript tolerance. -/
theorem blueprint_commutant_reconstruction : BlueprintCommutantReconstruction := by
  intro q d _ hq U ε hε hsmall hin
  let N := reconstructionSyncN q
  let t := reconstructionSyncT q
  let rho := reconstructionSyncRho q
  let e := (2:ℝ)^42*t^2
  have hN : 1 ≤ N := by dsimp [N,reconstructionSyncN]; omega
  have ht : t = dyadic (4*q+78) := reconstructionSyncT_eq q
  have he : 0 ≤ e := mul_nonneg (by norm_num) (sq_nonneg _)
  have hr := mul_nonneg (by norm_num : 0 ≤ (2:ℝ)^80) hε
  obtain ⟨V,⟨Q₀⟩,hedit⟩ := sync_blocks q U ε hε hsmall hin
  obtain ⟨Q, hne, _, _⟩ := Q₀.exists_nonzero V
  have hedit' : ∑ j, hsNorm ((V j).val - (Fin.append U U j).val)^2 ≤ e^2 := by
    apply hedit.trans
    dsimp only [e]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by decide)) (pow_nonneg (reconstructionSyncT_pos q).le _)
  have hid := sync_defect_budget q ε hsmall
  have hrho : rho ≤ 1/1024 := (dyadic_antitone (by omega : 10 ≤ 2*q+16)).trans (by norm_num [dyadic])
  obtain ⟨A,_,hA⟩ := blueprint_corrected_averaging_approximating_algebra U V N _ e _ rho hN hr he
    (reconstructionSyncRho_pos q) hrho hin Q hne hedit'
    (by rw [matrixScalarMixingError_markov]; exact Q.scalarCornerError_le (by norm_num) hne N)
    (reconstructionSync_gap_decay q) (by dsimp only [e]; rw [ht]; exact hid)
  refine ⟨A, sync_conclusion U N hN _ e _ (dyadic q) hr he hin V A hedit' hA
    (sync_projection_budget q) ?_ ?_ ?_⟩
  · dsimp only [e]; rw [ht]
    exact (sync_edit_time_budget q).trans (dyadic_antitone (by omega))
  · exact (sync_beta_budget q ε hsmall).trans (dyadic_antitone (by omega))
  · exact (sync_displacement_residual_budget q ε hsmall).trans (dyadic_antitone (by omega))

end PolyCounterexample.Spectral
