module

public import PolyCounterexample.Proof.Spectral.ProjectionSelection
public import PolyCounterexample.Proof.Spectral.BlueprintProjectionImprovement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-- The selection stage of `lem:expandingblocks`, directly from the stated
positive unital trace-preserving root-filter hypothesis. -/
theorem blueprint_selected_projection_family {d m : ℕ} [NeZero d] [NeZero m]
    (U : Fin m → UnitaryMatrix d) (Φ : CMatrix d →ₗ[ℂ] CMatrix d)
    (_hΦ1 : Φ 1 = 1) (hΦpos : ∀ X : CMatrix d, 0 ≤ X → 0 ≤ Φ X)
    (hΦtrace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ ≤ 1 / 4)
    (hfilter : ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      hsNorm (X - Φ X) ≤ Real.sqrt 192 * Real.sqrt (matrixCoordinateEnergy U X) + γ^128 ∧
      Real.sqrt (matrixCoordinateEnergy U (Φ X)) ≤ γ^128) :
    Nonempty (SelectedProjectionFamily U (1 / 192) (γ^32)) := by
  classical
  let a := γ^32
  let b := γ^128
  let Bad : CMatrix d → Prop := fun P ↦ IsStarProjection P ∧ P ≠ 0 ∧
    384 * matrixCoordinateEnergy U P + a * (normalizedTrace P).re <
      hsNorm (P - Φ P)^2 + 36 / a^2 * matrixCoordinateEnergy U (Φ P)
  have ha : 0 < a := pow_pos hγ0 _
  have hb : 0 ≤ b := (pow_pos hγ0 _).le
  have hκ : (0 : ℝ) < 1 / 192 := by norm_num
  have ha32 : a ≤ 1 / 32 := by
    have h := pow_le_pow_left₀ hγ0.le hγ4 32
    exact h.trans (by norm_num)
  have ha4 : a ≤ 1 / 4 := ha32.trans (by norm_num)
  have hpow : b^2 = a^8 := by
    dsimp [a, b]
    ring
  have hloss_identity : 38 * b^2 / a^3 = 38 * a^5 := by
    rw [hpow]
    field_simp
  have hloss : 38 * b^2 / a^3 ≤ a := by
    rw [hloss_identity]
    have ha4pow : a^4 ≤ (1 / 4 : ℝ)^4 := pow_le_pow_left₀ ha.le ha4 _
    have hcoef : 38 * a^4 ≤ 1 := by nlinarith
    calc
      38 * a^5 = a * (38 * a^4) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hcoef ha.le
      _ = a := mul_one a
  obtain ⟨R, hR, htrace, _, hex⟩ := exists_matrixProjection_excluding_two
    Bad (fun _ ↦ False) (fun P hP ↦ ⟨hP.1, hP.2.1⟩) (fun _ hP ↦ False.elim hP)
    (38 * b^2 / a^3) 0
    (fun s hs horth ↦ by
      have ht := blueprint_bad_family_bound U Φ (fun i : s ↦ i.val)
        (fun i ↦ (hs i.val i.prop).1)
        (fun i j hij ↦ horth i.prop j.prop (fun he ↦ hij (Subtype.ext he))) hb
        (fun X hX ↦ (hfilter X hX).1) (fun X hX ↦ (hfilter X hX).2)
        (fun i ↦ (hs i.val i.prop).2.2.le)
      rw [Finset.sum_coe_sort s (fun P : CMatrix d ↦ (normalizedTrace P).re)] at ht
      apply (le_div_iff₀ (pow_pos ha 3)).mpr
      calc
        (∑ P ∈ s, (normalizedTrace P).re) * a^3 =
            (a * ∑ P ∈ s, (normalizedTrace P).re) * a^2 := by ring
        _ ≤ ((2 + 36 / a^2) * b^2) * a^2 :=
          mul_le_mul_of_nonneg_right ht (sq_nonneg a)
        _ = 2 * a^2 * b^2 + 36 * b^2 := by field_simp
        _ ≤ 38 * b^2 := by
          have ha2 : a^2 ≤ 1 := by nlinarith
          have hprod : a^2 * b^2 ≤ b^2 := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right ha2 (sq_nonneg b)
          nlinarith)
    (fun s hs _ ↦ by
      have hs0 : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun P hP ↦ hs P hP)
      simp [hs0])
  have hRloss : (normalizedTrace (1 - R)).re ≤ a :=
    htrace.trans (by simpa only [add_zero] using hloss)
  have hcorrect : ∀ P, IsStarProjection P → P ≤ R →
      matrixCoordinateEnergy U P ≤ (1 / 192) * (normalizedTrace P).re / 64 →
        ∃ F, MatrixProjectionImprovement U (1 / 192) a P F := by
    intro P hP hPR he
    by_cases hp0 : P = 0
    · subst P
      exact ⟨0, matrixProjectionImprovement_self U (1 / 192) a hκ hP
        (by simp [matrixCoordinateEnergy])⟩
    by_cases hea : matrixCoordinateEnergy U P ≤ a * (normalizedTrace P).re
    · exact ⟨P, matrixProjectionImprovement_self U (1 / 192) a hκ hP hea⟩
    have hbig : a * (normalizedTrace P).re ≤ matrixCoordinateEnergy U P := le_of_not_ge hea
    have hsum : hsNorm (P - Φ P)^2 + 36 / a^2 * matrixCoordinateEnergy U (Φ P) ≤
        384 * matrixCoordinateEnergy U P + a * (normalizedTrace P).re :=
      le_of_not_gt (fun hbad ↦ (hex P hP hPR).1 ⟨hP, hp0, hbad⟩)
    have ht0 : 0 ≤ (normalizedTrace P).re :=
      (Complex.nonneg_iff.mp (normalizedTrace_nonneg P hP.nonneg)).1
    have ha_tr : a * (normalizedTrace P).re ≤ (normalizedTrace P).re / 32 := by
      calc
        _ ≤ (1 / 32 : ℝ) * (normalizedTrace P).re := mul_le_mul_of_nonneg_right ha32 ht0
        _ = _ := by ring
    have hbase : 384 * matrixCoordinateEnergy U P + a * (normalizedTrace P).re ≤
        (normalizedTrace P).re / 16 := by
      linarith
    have hsum' : hsNorm (P - Φ P)^2 + 36 / a^2 * matrixCoordinateEnergy U (Φ P) ≤
        (normalizedTrace P).re / 16 := hsum.trans hbase
    have hterm : 0 ≤ 36 / a^2 * matrixCoordinateEnergy U (Φ P) :=
      mul_nonneg (by positivity) (matrixCoordinateEnergy_nonneg U _)
    have hdist : hsNorm (Φ P - P)^2 ≤
        4 * (1 / 192 : ℝ)⁻¹ * matrixCoordinateEnergy U P := by
      rw [hsNorm_sub_comm]
      nlinarith [matrixCoordinateEnergy_nonneg U P]
    have henergy : matrixCoordinateEnergy U (Φ P) ≤
        a^2 * (normalizedTrace P).re / 36 := by
      have hc : 36 / a^2 * matrixCoordinateEnergy U (Φ P) ≤ (normalizedTrace P).re / 16 := by
        linarith [sq_nonneg (hsNorm (P - Φ P))]
      have hc' : 36 * matrixCoordinateEnergy U (Φ P) ≤
          ((normalizedTrace P).re / 16) * a^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos ha)).mp
        convert hc using 1
        ring
      nlinarith [sq_nonneg a]
    exact exists_matrixProjection_improvement_of_estimates hP
      (Matrix.nonneg_iff_posSemidef.mp (hΦpos P hP.nonneg)) U (1 / 192) a hκ ha.le
      (congrArg Complex.re (hΦtrace P)) hdist henergy he
  obtain ⟨n, hn, S, P, F, hS0, hSbase, hstep, hterm, hsum, hPmass, hFmass, hFe⟩ :=
    exists_matrixALTSelection_family U hκ (by norm_num) ha.le hR hcorrect
  exact ⟨⟨R, hR, hRloss, n, hn, S, P, F, hS0, hSbase, hstep, hterm, hsum, hPmass, hFmass, hFe⟩⟩

end PolyCounterexample.Spectral
