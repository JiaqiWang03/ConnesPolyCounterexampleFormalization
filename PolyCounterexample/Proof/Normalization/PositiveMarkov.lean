module

public import PolyCounterexample.Proof.Normalization.FiniteMarkov
public import ThomGame.Analysis.PositiveOperatorEstimates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

variable {n : ℕ} (μ : FiniteProbability n)

/-- Decode Euclidean coordinates by dividing out the probability-mass weights. -/
def decoding : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin n → ℂ) where
  toFun x i := (Real.sqrt (μ.mass i) : ℂ)⁻¹ * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

theorem sqrt_mass_ne_zero (i : Fin n) : (Real.sqrt (μ.mass i) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (μ.mass_pos i)).ne'

theorem decoding_embedding (f : Fin n → ℂ) : μ.decoding (μ.embedding f) = f := by
  ext i
  change (Real.sqrt (μ.mass i) : ℂ)⁻¹ * ((Real.sqrt (μ.mass i) : ℂ) * f i) = f i
  rw [inv_mul_cancel_left₀ (μ.sqrt_mass_ne_zero i)]

theorem embedding_decoding (x : EuclideanSpace ℂ (Fin n)) : μ.embedding (μ.decoding x) = x := by
  apply PiLp.ext
  intro i
  change (Real.sqrt (μ.mass i) : ℂ) * ((Real.sqrt (μ.mass i) : ℂ)⁻¹ * x i) = x i
  rw [mul_inv_cancel_left₀ (μ.sqrt_mass_ne_zero i)]

end PolyCounterexample.FiniteProbability

namespace PolyCounterexample.FiniteReversibleMarkov

open ThomGame.Analysis
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

/-- Transfer the Markov action to the probability-weighted Euclidean space. -/
def hilbertAction : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (μ.embedding.comp (P.action.comp μ.decoding)).toContinuousLinearMap

theorem hilbertAction_embedding (f : Fin n → ℂ) :
    P.hilbertAction (μ.embedding f) = μ.embedding (P.action f) := by
  change μ.embedding (P.action (μ.decoding (μ.embedding f))) = _
  rw [μ.decoding_embedding]

theorem hilbertAction_symmetric : P.hilbertAction.IsSymmetric := by
  intro x y
  obtain ⟨f, rfl⟩ := (show ∃ f, μ.embedding f = x from ⟨μ.decoding x, μ.embedding_decoding x⟩)
  obtain ⟨g, rfl⟩ := (show ∃ g, μ.embedding g = y from ⟨μ.decoding y, μ.embedding_decoding y⟩)
  change inner ℂ (P.hilbertAction (μ.embedding f)) (μ.embedding g) =
    inner ℂ (μ.embedding f) (P.hilbertAction (μ.embedding g))
  simp only [P.hilbertAction_embedding, μ.embedding_pairing]
  exact P.self_adjoint f g

theorem hilbertAction_norm_le : ‖P.hilbertAction‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  obtain ⟨f, rfl⟩ := (show ∃ f, μ.embedding f = x from ⟨μ.decoding x, μ.embedding_decoding x⟩)
  simpa only [P.hilbertAction_embedding, μ.embedding_norm, one_mul] using P.weighted_norm_contract f

theorem hilbertAction_nonneg (hP : P.positive) : 0 ≤ P.hilbertAction := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨P.hilbertAction_symmetric, ?_⟩
  intro x
  obtain ⟨f, rfl⟩ := (show ∃ f, μ.embedding f = x from ⟨μ.decoding x, μ.embedding_decoding x⟩)
  change 0 ≤ (inner ℂ (P.hilbertAction (μ.embedding f)) (μ.embedding f)).re
  rw [P.hilbertAction_embedding, μ.embedding_pairing, P.self_adjoint]
  exact hP f

theorem action_normSq_le_pairing (hP : P.positive) (f : Fin n → ℂ) :
    μ.normSq (P.action f) ≤ (μ.pairing f (P.action f)).re := by
  have h := positive_operator_apply_norm_sq_le P.hilbertAction (P.hilbertAction_nonneg hP)
    1 zero_le_one P.hilbertAction_norm_le (μ.embedding f)
  simpa only [P.hilbertAction_embedding, μ.embedding_norm_sq, μ.embedding_pairing, one_mul] using h

theorem action_sub_normSq_le_energy (hP : P.positive) (f : Fin n → ℂ) :
    μ.normSq (f - P.action f) ≤ P.energy f := by
  rw [μ.normSq_sub, P.energy_identity]
  linarith [P.action_normSq_le_pairing hP f]

theorem energy_action_le_defect (f : Fin n → ℂ) :
    P.energy (P.action f) ≤ μ.norm f * μ.norm (P.action f - P.action (P.action f)) := by
  calc
    _ = (μ.pairing (P.action f) (P.action f - P.action (P.action f))).re := by
      rw [P.energy_identity, μ.pairing_sub_right, Complex.sub_re, μ.pairing_self]
    _ ≤ μ.norm (P.action f) * μ.norm (P.action f - P.action (P.action f)) := μ.pairing_re_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (P.weighted_norm_contract f) (μ.norm_nonneg _)

end PolyCounterexample.FiniteReversibleMarkov
