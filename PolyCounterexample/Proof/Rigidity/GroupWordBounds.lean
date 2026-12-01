module

public import PolyCounterexample.Proof.Spectral.ApproximateConjugation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

/-- Invariant distance is preserved by taking inverses. -/
theorem dist_inv (a b : G) : L.dist a⁻¹ b⁻¹ = L.dist a b := by
  calc
    _ = L.value (a⁻¹ * (b * a⁻¹) * (a⁻¹)⁻¹) := by unfold dist; congr 1; group
    _ = L.dist b a := L.conj _ _
    _ = _ := L.dist_comm _ _

/-- Distance between group commutators is controlled by distances between their entries. -/
theorem dist_group_commutator (a b c d : G) :
    L.dist (a*b*a⁻¹*b⁻¹) (c*d*c⁻¹*d⁻¹) ≤ 2*L.dist a c + 2*L.dist b d := by
  have h1 := L.dist_mul_mul a b c d
  have h2 := L.dist_mul_mul (a*b) a⁻¹ (c*d) c⁻¹
  have h3 := L.dist_mul_mul (a*b*a⁻¹) b⁻¹ (c*d*c⁻¹) d⁻¹
  rw [L.dist_inv] at h2 h3
  linarith

end PolyCounterexample.Certificate.InvariantLength

namespace PolyCounterexample.Certificate

open IntegerRelations ThomGame.Word

/-- A single permitted relation suffices to check one rewriting rule. -/
theorem Rule.error_of {G : Type*} [Group G] (L : InvariantLength G) (xs : Fin 6 → G)
    (ε : ℝ) (rule : Rule) (hrel : L.value (eval xs (relator rule.relation)) ≤ ε) :
    L.dist (eval xs rule.left) (eval xs rule.right) ≤ ε := by
  have ho : L.value (eval xs rule.oriented) ≤ ε := by
    unfold Rule.oriented
    split <;> simp [eval_inverse, L.inv, hrel]
  rw [InvariantLength.dist, Rule.right, eval_inverse, inv_inv, Rule.left,
    ← eval_append, List.take_append_drop]
  have he : eval xs rule.oriented =
      eval xs (rule.oriented.take rule.shift) * eval xs (rule.oriented.drop rule.shift) := by
    rw [← eval_append, List.take_append_drop]
  calc
    L.value (eval xs rule.rotated) =
        L.value ((eval xs (rule.oriented.take rule.shift))⁻¹ * eval xs rule.oriented *
          ((eval xs (rule.oriented.take rule.shift))⁻¹)⁻¹) := by
      rw [Rule.rotated, eval_append, he]
      congr 1
      group
    _ = L.value (eval xs rule.oriented) := L.conj _ _
    _ ≤ ε := ho

/-- A matched relation replacement changes evaluation by at most the relation defect. -/
theorem replace_error_of {G : Type*} [Group G] (L : InvariantLength G) (xs : Fin 6 → G)
    (ε : ℝ) (rule : Rule) (hrel : L.value (eval xs (relator rule.relation)) ≤ ε)
    (position : ℕ) (word : SignedWord) (hmatch : ruleMatches rule position word = true) :
    L.dist (eval xs (replace rule position word)) (eval xs word) ≤ ε := by
  have hm : (word.drop position).take rule.left.length = rule.left := by
    simpa only [ruleMatches, beq_iff_eq] using hmatch
  have hw : word.take position ++ rule.left ++ word.drop (position + rule.left.length) = word := by
    calc
      _ = word.take position ++ (word.drop position).take rule.left.length ++
          (word.drop position).drop rule.left.length := by rw [hm, List.drop_drop]
      _ = word := by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hval : eval xs word = eval xs (word.take position) * eval xs rule.left *
      eval xs (word.drop (position + rule.left.length)) := by
    rw [← eval_append, ← eval_append, hw]
  rw [replace, eval_reduce, eval_append, eval_append, hval,
    L.dist_mul_right, L.dist_mul_left, L.dist_comm]
  exact rule.error_of L xs ε hrel

end PolyCounterexample.Certificate
