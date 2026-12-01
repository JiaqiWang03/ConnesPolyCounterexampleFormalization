module

public import PolyCounterexample.Proof.Rigidity.CommutatorWords
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

open ThomGame.Analysis
variable {n : ℕ} [NeZero n]

/-- The matrix commutator error is symmetric in its two unitary arguments. -/
theorem commError_swap (a b : UnitaryMatrix n) : commError a.val b = commError b.val a :=
  hsNorm_sub_comm _ _

/-- Joint unitary conjugation preserves the matrix commutator error. -/
theorem commError_joint_conjugation (a b V : UnitaryMatrix n) :
    commError (V*a*V⁻¹).val (V*b*V⁻¹) = commError a.val b := by
  have he := commError_conjugation a.val V⁻¹ (V*b*V⁻¹)
  rw [inv_inv] at he
  have hid : V⁻¹ * (V*b*V⁻¹) * V = b := by group
  rw [hid] at he
  exact he

/-- Lemma 5.3. Braces denote the multiplicative group commutator; the
outer brackets are the additive matrix commutator. -/
theorem commutator_transport (a b c : UnitaryMatrix n) :
    commError b.val (a*c*a⁻¹*c⁻¹) ≤
      2 * commError b.val c + 2 * commError a.val (a*b*a⁻¹*b⁻¹) +
        commError c.val (a*b*a⁻¹*b⁻¹) := by
  let q := a*b*a⁻¹*b⁻¹
  let C := a*c*a⁻¹
  have h1 := commError_mul q.val a c
  have h2 := commError_mul q.val (a*c) a⁻¹
  rw [commError_inv] at h2
  have hC : commError C.val q ≤ 2 * commError a.val q + commError c.val q := by
    rw [commError_swap C q]
    rw [commError_swap a q, commError_swap c q]
    change commError q.val (a*c*a⁻¹) ≤ _
    linarith
  have hprod := commError_mul C.val q⁻¹ (q*b)
  rw [inv_mul_cancel_left, commError_inv] at hprod
  have hconj : commError C.val (q*b) = commError c.val b := by
    have hid : q*b = a*b*a⁻¹ := by dsimp [q]; group
    rw [hid]
    exact commError_joint_conjugation c b a
  rw [hconj] at hprod
  have hlast := commError_mul b.val C c⁻¹
  rw [commError_inv] at hlast
  rw [commError_swap C b] at hprod
  rw [commError_swap c b] at hprod
  change commError b.val (C*c⁻¹) ≤ _
  linarith

end PolyCounterexample.Rigidity
