module

public import PolyCounterexample.Proof.Normalization.PartitionEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem comparison_quadratic_identity (s : Setoid (Fin n)) (f : Fin n → ℂ) :
    μ.normSq (P.action f - μ.partitionAverage s f) =
      (μ.pairing f (P.action (P.action f) - P.action f)).re +
      (μ.pairing f (P.action f - μ.partitionAverage s (P.action f))).re +
      (μ.pairing f (μ.partitionAverage s f - P.action (μ.partitionAverage s f))).re := by
  simp only [μ.normSq_sub, μ.pairing_sub_right, Complex.sub_re]
  have hPP : (μ.pairing f (P.action (P.action f))).re = μ.normSq (P.action f) := by
    rw [← P.self_adjoint, μ.pairing_self]
  have hEP : (μ.pairing f (μ.partitionAverage s (P.action f))).re =
      (μ.pairing (P.action f) (μ.partitionAverage s f)).re := by
    rw [← μ.partitionAverage_self_adjoint, μ.pairing_re_symm]
  have hPE : (μ.pairing f (P.action (μ.partitionAverage s f))).re =
      (μ.pairing (P.action f) (μ.partitionAverage s f)).re := by rw [P.self_adjoint]
  rw [hPP, hEP, hPE, μ.partitionAverage_pairing]
  ring

theorem comparison_normSq_le (s : Setoid (Fin n)) (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1)
    {δ a b : ℝ}
    (hδ : μ.norm (P.action (P.action f) - P.action f) ≤ δ)
    (ha : μ.norm (P.action f - μ.partitionAverage s (P.action f)) ≤ a)
    (hb : μ.norm (μ.partitionAverage s f - P.action (μ.partitionAverage s f)) ≤ b) :
    μ.normSq (P.action f - μ.partitionAverage s f) ≤ δ + a + b := by
  have hpair (y : Fin n → ℂ) {c : ℝ} (hy : μ.norm y ≤ c) : (μ.pairing f y).re ≤ c := by
    calc
      _ ≤ μ.norm f * μ.norm y := μ.pairing_re_le f y
      _ ≤ 1 * μ.norm y := mul_le_mul_of_nonneg_right (μ.norm_le_one f hf) (μ.norm_nonneg y)
      _ ≤ c := by simpa only [one_mul] using hy
  rw [P.comparison_quadratic_identity]
  exact add_le_add (add_le_add (hpair _ hδ) (hpair _ ha)) (hpair _ hb)

end PolyCounterexample.FiniteReversibleMarkov

namespace PolyCounterexample.Normalization

/-- Lemma 4.1, including arbitrary positive atom weights and the exact dyadic tolerance. -/
theorem markov_partition_estimate : MarkovPartitionEstimate := by
  intro n μ P hP ζ hζ hζ₁ hdefect
  let ρ : ℝ := ζ^4 / 2^12
  let δ : ℝ := ζ^12 / 2^42
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    have h := pow_le_one₀ hζ.le hζ₁.le (n := 4)
    dsimp [ρ]
    norm_num at ⊢
    linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hbudget : δ = ρ^3 / 64 := by
    dsimp [δ, ρ]
    norm_num
    ring
  have hrev (f : Fin n → ℂ) :
      μ.norm (P.action f - P.action (P.action f)) = μ.norm (P.action (P.action f) - P.action f) := by
    rw [← μ.embedding_norm, ← μ.embedding_norm, map_sub, map_sub, norm_sub_rev]
  have hdefect' : ∀ f, (∀ i, ‖f i‖ ≤ 1) → μ.norm (P.action f - P.action (P.action f)) ≤ δ := by
    intro f hf
    rw [hrev]
    exact hdefect f hf
  obtain ⟨π, B, hB, hexp, hb⟩ := P.exists_low_boundary_partition hP hδ hρ hρ₁ hbudget.le hdefect'
  refine ⟨π.setoid, ?_⟩
  intro f hf
  have ha := P.partition_smoothing_norm π B hδ hρ hρ₁ hbudget.le hB hb hexp hdefect' f hf
  have hc := P.partition_invariance_norm hP π hρ.le hb f hf
  have hsq := P.comparison_normSq_le π.setoid f hf (hdefect f hf) ha hc
  have hsqrt : Real.sqrt ρ = ζ^2 / 64 := by
    have he : (ζ^2 / 64)^2 = ρ := by dsimp [ρ]; norm_num; ring
    have hs := Real.sq_sqrt hρ.le
    nlinarith [Real.sqrt_nonneg ρ, sq_nonneg ζ]
  have hδsmall : δ ≤ Real.sqrt ρ := by
    have hp : ρ^3 ≤ ρ := by
      have hh := pow_le_one₀ hρ.le hρ₁ (n := 2)
      nlinarith [mul_le_mul_of_nonneg_left hh hρ.le]
    have hroot := Real.sq_sqrt hρ.le
    have hn := Real.sqrt_nonneg ρ
    rw [hbudget]
    nlinarith
  apply Real.sqrt_le_iff.mpr
  refine ⟨hζ.le, ?_⟩
  change μ.normSq (P.action f - μ.partitionAverage π.setoid f) ≤ ζ^2
  change μ.normSq (P.action f - μ.partitionAverage π.setoid f) ≤ δ + 44 * Real.sqrt ρ + 4 * Real.sqrt ρ at hsq
  rw [hsqrt] at hsq hδsmall
  nlinarith [sq_nonneg ζ]

end PolyCounterexample.Normalization
