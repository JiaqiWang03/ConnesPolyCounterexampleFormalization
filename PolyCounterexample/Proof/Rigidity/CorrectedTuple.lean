module

public import PolyCounterexample.Spec.CorrectedTuple
public import PolyCounterexample.Proof.Rigidity.SignRounding
public import PolyCounterexample.Proof.Rigidity.SymmetryTupleCorrection
public import PolyCounterexample.Proof.Algebra.Words
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rounding

open ThomGame.Analysis

/-- Word evaluation agrees with the free-monoid lift. -/
theorem evalWord_eq_lift {d N : ℕ} (A : Fin N → CMatrix d) (w : List (Fin N)) :
    evalWord A w = FreeMonoid.lift A (FreeMonoid.ofList w) := by
  simp [evalWord, FreeMonoid.lift_apply]

/-- Matrix-valued word evaluation is the underlying matrix of the unitary lift. -/
theorem evalWord_unitary {d N : ℕ} (S : Fin N → UnitaryMatrix d) (w : List (Fin N)) :
    evalWord (fun j => (S j).val) w = (FreeMonoid.lift S (FreeMonoid.ofList w)).val := by
  rw [FreeMonoid.lift_apply]
  change (w.map (fun j => (S j).val)).prod = ((w.map S).prod).val
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (S j).val*(w.map (fun j => (S j).val)).prod = (S j).val*((w.map S).prod).val
    rw [ih]

/-- Every generator occurs in at least one retained literal penalty. -/
theorem literal_penalty_coverage : ∀ j : Fin 6, ∃ k : Fin 15, j ∈ retainedPenalty k := by
  intro j
  fin_cases j
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨0, by decide⟩

/-- Every retained literal penalty has length at most 72. -/
theorem literal_penalty_length (k : Fin 15) : (retainedPenalty k).length ≤ 72 := by
  fin_cases k <;> decide

/-- A word perturbation adds its error to the original relation residual. -/
theorem residual_after_word_perturb {d N : ℕ} (A B : Fin N → CMatrix d)
    (w : List (Fin N)) {η ρ : ℝ}
    (hres : hsNorm (1-evalWord A w) ≤ ρ)
    (hdist : hsNorm (evalWord A w-evalWord B w) ≤ η) :
    hsNorm (1-evalWord B w) ≤ ρ+η := by
  have he := hsNorm_add_le (1-evalWord A w) (evalWord A w-evalWord B w)
  rw [sub_add_sub_cancel] at he
  exact he.trans (add_le_add hres hdist)

/-- Round a contraction tuple to a symmetric tuple with exact finite orders and small residuals. -/
theorem corrected_tuple : CorrectedTuple := by
  intro d _ A hA hAnorm
  dsimp only
  let ρ := roundingPenalty A (fun i => retainedPenalty i)
  obtain ⟨hρ,hsym,hnear,hres,_⟩ := matrix_sign_rounding d 6 15 A (fun i => retainedPenalty i) hA hAnorm literal_penalty_coverage
  change 0 ≤ ρ at hρ
  let S : Fin 6 → UnitaryMatrix d := fun j => ⟨matrixSign (A j), by
    constructor <;> simpa only [(hsym j).1] using (hsym j).2⟩
  have hS (j : Fin 6) : S j*S j = 1 := by apply Subtype.ext; exact (hsym j).2
  have hShat (j : Fin 6) : hsNorm (A j-(S j).val) ≤ Real.sqrt (ρ/2) := hnear j
  have hSnorm (j : Fin 6) : matrixOpNorm (S j).val ≤ 1 := matrixOpNorm_unitary_le _
  have hhalf : Real.sqrt (ρ/2) ≤ (3/4)*Real.sqrt ρ := by
    have hs := Real.sq_sqrt (show 0 ≤ ρ/2 by positivity)
    have ht := Real.sq_sqrt hρ
    nlinarith [Real.sqrt_nonneg (ρ/2), Real.sqrt_nonneg ρ]
  have hresS (k : Fin 15) : hsNorm (1-evalWord (fun j => (S j).val) (retainedPenalty k)) ≤
      Real.sqrt ρ+(retainedPenalty k).length*Real.sqrt (ρ/2) :=
    residual_after_word_perturb A (fun j => (S j).val) (retainedPenalty k) (hres k)
      (evalWord_perturb A (fun j => (S j).val) hAnorm hSnorm (Real.sqrt_nonneg _) hShat _)
  have ht6 : unitaryLength ((S 3*S 5)^6) ≤ 10*Real.sqrt ρ := by
    have he := hresS 0
    rw [evalWord_unitary S (retainedPenalty 0)] at he
    have hw : FreeMonoid.lift S (retainedPenalty 0) = (S 3*S 5)^6 := by
      change FreeMonoid.lift S ((X4*X6)^6) = _
      rw [map_pow, map_mul]
      change ((FreeMonoid.lift S (FreeMonoid.of (3 : Fin 6)))*(FreeMonoid.lift S (FreeMonoid.of (5 : Fin 6))))^6 = _
      simp
    change hsNorm (1-(FreeMonoid.lift S (retainedPenalty 0)).val) ≤ _ at he
    rw [hw, hsNorm_sub_comm] at he
    have hlen : (retainedPenalty 0).length = 12 := by decide
    rw [hlen] at he
    change hsNorm (((S 3*S 5)^6).val-1) ≤ _
    norm_num only [Nat.cast_ofNat] at he
    linarith
  have hs3 : unitaryLength ((S 5*S 0)^3) ≤ 6*Real.sqrt ρ := by
    have he := hresS 1
    rw [evalWord_unitary S (retainedPenalty 1)] at he
    have hw : FreeMonoid.lift S (retainedPenalty 1) = (S 5*S 0)^3 := by
      change FreeMonoid.lift S ((X6*X1)^3) = _
      rw [map_pow, map_mul]
      change ((FreeMonoid.lift S (FreeMonoid.of (5 : Fin 6)))*(FreeMonoid.lift S (FreeMonoid.of (0 : Fin 6))))^3 = _
      simp
    change hsNorm (1-(FreeMonoid.lift S (retainedPenalty 1)).val) ≤ _ at he
    rw [hw, hsNorm_sub_comm] at he
    have hlen : (retainedPenalty 1).length = 6 := by decide
    rw [hlen] at he
    change hsNorm (((S 5*S 0)^3).val-1) ≤ _
    norm_num only [Nat.cast_ofNat] at he
    nlinarith [Real.sqrt_nonneg ρ]
  obtain ⟨T,hT,hT6,hT3,hTS⟩ := correct_symmetry_tuple S hS (Real.sqrt_nonneg ρ) ht6 hs3
  have hnearT (j : Fin 6) : hsNorm (A j-(T j).val) ≤ 11*Real.sqrt ρ := by
    have he := hsNorm_add_le (A j-(S j).val) ((S j).val-(T j).val)
    rw [sub_add_sub_cancel] at he
    have hd := hTS j
    change hsNorm ((S j).val-(T j).val) ≤ 10*Real.sqrt ρ at hd
    have hn := hShat j
    nlinarith [Real.sqrt_nonneg ρ]
  refine ⟨T,hT,hT6,hT3,hnearT,?_⟩
  intro k
  have hp := evalWord_perturb A (fun j => (T j).val) hAnorm (fun j => matrixOpNorm_unitary_le _)
    (show 0 ≤ 11*Real.sqrt ρ by positivity) hnearT (retainedPenalty k)
  have hb := residual_after_word_perturb A (fun j => (T j).val) (retainedPenalty k) (hres k) hp
  rw [evalWord_unitary T (retainedPenalty k), hsNorm_sub_comm] at hb
  change unitaryLength (FreeMonoid.lift T (retainedPenalty k)) ≤
    Real.sqrt ρ+(retainedPenalty k).length*(11*Real.sqrt ρ) at hb
  have hlen : ((retainedPenalty k).length:ℝ) ≤ 72 := Nat.cast_le.mpr (literal_penalty_length k)
  have hbound := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 11*Real.sqrt ρ by positivity)
  change unitaryLength (FreeMonoid.lift T (retainedPenalty k)) ≤ 793*Real.sqrt ρ
  linarith

end PolyCounterexample.Rounding
