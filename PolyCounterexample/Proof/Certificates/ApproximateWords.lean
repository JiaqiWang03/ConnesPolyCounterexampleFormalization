module

public import PolyCounterexample.Proof.Certificates.DerivationForest
public import ThomGame.Analysis.UnitaryHilbertSchmidt
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate

open IntegerRelations ThomGame.Word

/-- A nonnegative, inversion- and conjugation-invariant length with the triangle inequality. -/
structure InvariantLength (G : Type*) [Group G] where
  value : G → ℝ
  nonneg : ∀ a, 0 ≤ value a
  one : value 1 = 0
  inv : ∀ a, value a⁻¹ = value a
  conj : ∀ a b, value (a * b * a⁻¹) = value b
  mul_le : ∀ a b, value (a * b) ≤ value a + value b

namespace InvariantLength

variable {G : Type*} [Group G] (L : InvariantLength G)

/-- The right-invariant distance associated with an invariant length. -/
def dist (a b : G) : ℝ := L.value (a * b⁻¹)

theorem dist_self (a : G) : L.dist a a = 0 := by simp [dist, L.one]

theorem dist_comm (a b : G) : L.dist a b = L.dist b a := by
  unfold dist
  rw [← L.inv (a * b⁻¹), mul_inv_rev, inv_inv]

theorem dist_triangle (a b c : G) : L.dist a c ≤ L.dist a b + L.dist b c := by
  unfold dist
  have he : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by group
  rw [he]
  exact L.mul_le _ _

theorem dist_mul_left (a b c : G) : L.dist (a * b) (a * c) = L.dist b c := by
  unfold dist
  have he : a * b * (a * c)⁻¹ = a * (b * c⁻¹) * a⁻¹ := by group
  rw [he, L.conj]

theorem dist_mul_right (a b c : G) : L.dist (a * c) (b * c) = L.dist a b := by
  unfold dist
  congr 1
  group

end InvariantLength

/-- Unitary length packaged as an invariant length on the unitary group. -/
def matrixInvariantLength (d : ℕ) : InvariantLength (ThomGame.Analysis.UnitaryMatrix d) where
  value := ThomGame.Analysis.unitaryLength
  nonneg := ThomGame.Analysis.unitaryLength_nonneg
  one := ThomGame.Analysis.unitaryLength_one
  inv := ThomGame.Analysis.unitaryLength_inv
  conj := ThomGame.Analysis.unitaryLength_conj
  mul_le := ThomGame.Analysis.unitaryLength_mul_le

/-- One relator rewrite moves a word by at most the common relator error. -/
theorem Rule.error {G : Type*} [Group G] (L : InvariantLength G) (xs : Fin 6 → G)
    (ε : ℝ) (hrel : ∀ i, L.value (eval xs (relator i)) ≤ ε) (rule : Rule) :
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

/-- A matching replacement changes the word distance by at most the relator error. -/
theorem replace_error {G : Type*} [Group G] (L : InvariantLength G) (xs : Fin 6 → G)
    (ε : ℝ) (hrel : ∀ i, L.value (eval xs (relator i)) ≤ ε)
    (rule : Rule) (position : ℕ) (word : SignedWord)
    (hmatch : ruleMatches rule position word = true) :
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
  exact rule.error L xs ε hrel

/-- A checked derivation has distance from its root bounded by its depth times the relator error. -/
theorem forest_error {G : Type*} [Group G] (L : InvariantLength G) (xs : Fin 6 → G)
    (ε : ℝ) (hrel : ∀ i, L.value (eval xs (relator i)) ≤ ε)
    (rules : DataTable Rule) (roots : DataTable SignedWord) (nodes : DataTable Node)
    (hchecks : ∀ i, i < nodes.size → checkNode rules roots nodes i = true) :
    ∀ i, i < nodes.size →
      L.dist (eval xs (nodes.get i).word) (eval xs (roots.get (nodes.get i).root)) ≤
        ((nodes.get i).depth : ℝ) * ε := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hc := hchecks i hi
    simp only [checkNode, dite_eq_left hi] at hc
    cases he : (nodes.get i).edge with
    | none =>
      simp only [he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rw [hc.2, L.dist_self, hc.1.2, Nat.cast_zero, zero_mul]
    | some edge =>
      obtain ⟨parent, position, ruleIndex⟩ := edge
      simp only [he] at hc
      split at hc
      next hp =>
        split at hc
        next hr =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨hm, hw⟩, hroot⟩, hdepth⟩ := hc
          have hrec := ih parent hp (Nat.lt_trans hp hi)
          have hstep : L.dist (eval xs (nodes.get i).word) (eval xs (nodes.get parent).word) ≤ ε := by
            rw [hw]
            exact replace_error L xs ε hrel _ _ _ hm
          calc
            _ = L.dist (eval xs (nodes.get i).word)
                (eval xs (roots.get (nodes.get parent).root)) := by rw [hroot]
            _ ≤ L.dist (eval xs (nodes.get i).word) (eval xs (nodes.get parent).word) +
                L.dist (eval xs (nodes.get parent).word) (eval xs (roots.get (nodes.get parent).root)) :=
              L.dist_triangle _ _ _
            _ ≤ ε + ((nodes.get parent).depth : ℝ) * ε := add_le_add hstep hrec
            _ = ((nodes.get i).depth : ℝ) * ε := by
              rw [hdepth, Nat.cast_add, Nat.cast_one]
              ring
        next _ => simp at hc
      next _ => simp at hc

end PolyCounterexample.Certificate
