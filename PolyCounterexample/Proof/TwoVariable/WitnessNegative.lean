module

public import PolyCounterexample.Proof.TwoVariable.WitnessWordTrace
public import PolyCounterexample.Proof.TwoVariable.WitnessSelfadjoint
public import PolyCounterexample.Spec.BlockTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Matrix Quartic
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Algebra ℚ A] [StarModule ℚ A] [Algebra ℤ A] [IsScalarTower ℚ ℂ A]

/-- Block trace applies a linear functional to the matrix trace. -/
theorem blockTrace_apply (τ : A →ₗ[ℂ] ℂ) (M : Matrix (Fin 12) (Fin 12) A) :
    blockTrace τ M = τ (Matrix.trace M)/12 := by
  change (1/12:ℂ)*τ (Matrix.trace M) = _
  ring

/-- A unital functional gives block trace one on the identity matrix. -/
theorem blockTrace_one (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) : blockTrace τ 1 = 1 := by
  rw [blockTrace_apply,Matrix.trace_one]
  have he : (12:A) = (12:ℂ) • (1:A) := by simp only [Algebra.smul_def,map_ofNat,mul_one]
  norm_num only [Fintype.card_fin] at *
  rw [he,map_smul,hτ]
  norm_num

/-- Block trace intertwines star operations for a star-compatible functional. -/
theorem blockTrace_star (τ : A →ₗ[ℂ] ℂ) (hτ : ∀ a, τ (star a) = star (τ a))
    (M : Matrix (Fin 12) (Fin 12) A) : blockTrace τ (star M) = star (blockTrace τ M) := by
  rw [blockTrace_apply,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose,hτ,blockTrace_apply]
  simp

/-- Block trace commutes with rational scalar multiplication. -/
theorem blockTrace_rat_smul (τ : A →ₗ[ℂ] ℂ) (q : ℚ) (M : Matrix (Fin 12) (Fin 12) A) :
    blockTrace τ (q • M) = (q:ℂ)*blockTrace τ M := by
  rw [← Rat.cast_smul_eq_qsmul ℂ,map_smul,smul_eq_mul]

/-- The witness evaluates `G` to the stated negative block trace. -/
theorem witness_G_negative (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ a, τ (star a) = star (τ a)) (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u)
    (hf : τ (multiEval (R := ℤ) (formalValues ds) formalFFlat) = -1) :
    blockTrace τ (evalPair witnessX (witnessY ds) G) = -1/12 := by
  have ht : blockTrace τ (evalPair witnessX (witnessY ds) (encode formalFFlat)) = -1/12 := by
    rw [blockTrace_apply,witness_encode_trace ds hs,hf]
  simp only [G,map_smul,map_add,pairEval_star _ _ witnessX_selfadjoint (witnessY_selfadjoint ds hs),
    blockTrace_rat_smul,blockTrace_star τ hτ,ht]
  norm_num

/-- The witness evaluates `psi` to block trace `-81`. -/
theorem witness_psi_negative (τ : A →ₗ[ℂ] ℂ) (hτ1 : τ 1 = 1)
    (hτ : ∀ a, τ (star a) = star (τ a)) (ds : Symbol → A)
    (hs : ∀ u : Symbol, 15 ≤ u.val → star (ds u) = ds u)
    (hf : τ (multiEval (R := ℤ) (formalValues ds) formalFFlat) = -1) :
    blockTrace τ (evalPair witnessX (witnessY ds) psi) = -81 := by
  simp only [psi,map_smul,map_add,map_one,map_pow,witnessX_chi,smul_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero,blockTrace_rat_smul,blockTrace_one τ hτ1,witness_G_negative τ hτ ds hs hf]
  norm_num

end PolyCounterexample.TwoVariable
