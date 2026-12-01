module

public import PolyCounterexample.Proof.Normalization.FiniteMarkov
public import ThomGame.Analysis.FiniteRandomSigns
import Mathlib.Tactic

/-! The exceptional-set argument in Lemma 4.1. The signs and their finite
average are explicit; the bound has no dependence on atom weights or count. -/

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

open scoped BigOperators
open ThomGame.Analysis
variable {n : ℕ} (μ : FiniteProbability n)

theorem disjoint_signs_contraction (G : Finset (Finset (Fin n)))
    (hG : (G : Set (Finset (Fin n))).Pairwise Disjoint)
    (ε : G → Bool) (i : Fin n) :
    ‖finiteSignSum (fun S : G => μ.indicator S.val) ε i‖ ≤ 1 := by
  classical
  simp only [finiteSignSum, Finset.sum_apply, Pi.smul_apply]
  by_cases hi : ∃ S : G, i ∈ S.val
  · obtain ⟨S, hiS⟩ := hi
    rw [Finset.sum_eq_single S]
    · cases h : ε S <;> simp [finiteSign, indicator, hiS]
    · intro T _ hTS
      have hnot : i ∉ T.val := by
        intro hiT
        exact Finset.disjoint_left.mp (hG T.property S.property (Subtype.val_injective.ne hTS)) hiT hiS
      simp [indicator, hnot]
    · simp
  · have hz : ∀ S : G, i ∉ S.val := by simpa using hi
    simp [indicator, hz]

theorem disjoint_images_normSq_sum_le (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hT : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (T f) ≤ δ)
    (G : Finset (Finset (Fin n)))
    (hG : (G : Set (Finset (Fin n))).Pairwise Disjoint) :
    ∑ S ∈ G, μ.normSq (T (μ.indicator S)) ≤ δ^2 := by
  classical
  let L := (μ.embedding.comp T).restrictScalars ℝ
  have h (ε : G → Bool) :
      ‖finiteSignSum (fun S : G => μ.embedding (T (μ.indicator S.val))) ε‖^2 ≤ δ^2 := by
    change ‖finiteSignSum (fun S : G => L (μ.indicator S.val)) ε‖^2 ≤ δ^2
    rw [← finiteSignSum_map L]
    change ‖μ.embedding (T (finiteSignSum (fun S : G => μ.indicator S.val) ε))‖^2 ≤ δ^2
    rw [μ.embedding_norm]
    exact (sq_le_sq₀ (μ.norm_nonneg _) hδ).mpr
      (hT _ (μ.disjoint_signs_contraction G hG ε))
  have he := Finset.expect_le Finset.univ_nonempty (fun ε _ => h ε)
  rw [finiteSignSum_expect_norm_sq] at he
  rw [← Finset.sum_coe_sort G (fun S => μ.normSq (T (μ.indicator S)))]
  simpa only [μ.embedding_norm_sq] using he

/-- Find a small exceptional set outside which indicator images have controlled norm. -/
theorem exists_exceptional_set (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    {δ r : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r)
    (hT : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (T f) ≤ δ) :
    ∃ B : Finset (Fin n), μ.setMass B ≤ δ^2 / r^2 ∧
      ∀ S : Finset (Fin n), Disjoint S B →
        μ.norm (T (μ.indicator S)) ≤ r * Real.sqrt (μ.setMass S) := by
  classical
  let goodFamily (G : Finset (Finset (Fin n))) : Prop :=
    (G : Set (Finset (Fin n))).Pairwise Disjoint ∧
      ∀ S ∈ G, r * Real.sqrt (μ.setMass S) < μ.norm (T (μ.indicator S))
  let families := Finset.univ.filter goodFamily
  have hempty : ∅ ∈ families := by simp [families, goodFamily]
  obtain ⟨G, hGmem, hGmax⟩ := Finset.exists_max_image families Finset.card ⟨∅, hempty⟩
  have hG := (Finset.mem_filter.mp hGmem).2
  let B := G.biUnion id
  refine ⟨B, ?_, ?_⟩
  · apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    calc
      μ.setMass B * r^2 = ∑ S ∈ G, r^2 * μ.setMass S := by
        rw [show B = G.biUnion id from rfl, μ.setMass_biUnion G hG.1, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun S _ => mul_comm _ _)
      _ ≤ ∑ S ∈ G, μ.normSq (T (μ.indicator S)) := by
        apply Finset.sum_le_sum
        intro S hS
        have hs := (sq_le_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) (μ.norm_nonneg _)).mpr (hG.2 S hS).le
        simpa only [mul_pow, Real.sq_sqrt (μ.setMass_nonneg S), μ.norm_sq] using hs
      _ ≤ δ^2 := μ.disjoint_images_normSq_sum_le T hδ hT G hG.1
  · intro S hSB
    by_contra hnot
    have hbad := lt_of_not_ge hnot
    have hSnonempty : S.Nonempty := by
      by_contra he
      have hz := Finset.not_nonempty_iff_eq_empty.mp he
      subst S
      have hi : μ.indicator ∅ = 0 := by ext i; simp [indicator]
      simp [hi, setMass, norm, normSq] at hbad
    have hSG : S ∉ G := by
      intro hS
      obtain ⟨i, hi⟩ := hSnonempty
      have hiB : i ∈ B := Finset.mem_biUnion.mpr ⟨S, hS, hi⟩
      exact Finset.disjoint_left.mp hSB hi hiB
    have hnew : goodFamily (insert S G) := by
      constructor
      · rw [Finset.coe_insert, Set.pairwise_insert_of_symm]
        refine ⟨hG.1, ?_⟩
        intro Q hQ _
        exact hSB.mono_right (fun i hi => Finset.mem_biUnion.mpr ⟨Q, hQ, hi⟩)
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact hbad
        · exact hG.2 Q hQ
    have hmax := hGmax (insert S G) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩)
    rw [Finset.card_insert_of_notMem hSG] at hmax
    omega

end PolyCounterexample.FiniteProbability

namespace PolyCounterexample.FiniteReversibleMarkov

variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Specialize the exceptional-set construction to the one-step Markov defect. -/
theorem exists_small_exceptional_set {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ : 0 < ρ)
    (hbudget : δ ≤ ρ^3 / 64)
    (hP : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (P.action f - P.action (P.action f)) ≤ δ) :
    ∃ B : Finset (Fin n), μ.setMass B ≤ ρ^2 ∧
      ∀ S : Finset (Fin n), Disjoint S B →
        μ.norm (P.action (μ.indicator S) - P.action (P.action (μ.indicator S))) ≤
          (ρ^2 / 64) * Real.sqrt (μ.setMass S) := by
  obtain ⟨B, hB, hrest⟩ := μ.exists_exceptional_set (P.action - P.action.comp P.action)
    hδ (by positivity : 0 < ρ^2 / 64) hP
  refine ⟨B, hB.trans ?_, hrest⟩
  apply (div_le_iff₀ (by positivity : 0 < (ρ^2 / 64)^2)).mpr
  calc
    δ^2 ≤ (ρ^3 / 64)^2 := (sq_le_sq₀ hδ (by positivity)).mpr hbudget
    _ = ρ^2 * (ρ^2 / 64)^2 := by ring

end PolyCounterexample.FiniteReversibleMarkov
