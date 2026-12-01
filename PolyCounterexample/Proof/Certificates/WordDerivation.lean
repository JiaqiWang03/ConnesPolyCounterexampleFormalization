module

public import PolyCounterexample.Spec.IntegerRelations
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Certificate

open IntegerRelations ThomGame.Word

/-- A relator rewrite, described by its orientation, rotation, and split. -/
structure Rule where
  relation : Fin 15
  invert : Bool
  shift : ℕ
  splitAt : ℕ
  deriving DecidableEq

/-- The relator selected by a rule, inverted when requested. -/
def Rule.oriented (rule : Rule) : SignedWord :=
  if rule.invert then inverse (relator rule.relation) else relator rule.relation

/-- The cyclic rotation of the oriented relator used by a rule. -/
def Rule.rotated (rule : Rule) : SignedWord :=
  rule.oriented.drop rule.shift ++ rule.oriented.take rule.shift

/-- The subword replaced by a rule. -/
def Rule.left (rule : Rule) : SignedWord := rule.rotated.take rule.splitAt

/-- The inverse of the complementary subword, giving the replacement. -/
def Rule.right (rule : Rule) : SignedWord := inverse (rule.rotated.drop rule.splitAt)

/-- Every rule preserves the group value when all relators evaluate to one. -/
theorem Rule.sound {G : Type*} [Group G] (xs : Fin 6 → G)
    (hrel : ∀ i, eval xs (relator i) = 1) (rule : Rule) :
    eval xs rule.left = eval xs rule.right := by
  have ho : eval xs rule.oriented = 1 := by
    unfold Rule.oriented
    split <;> simp [hrel]
  have hr : eval xs rule.rotated = 1 := by
    apply (eval_rotation_eq_one_iff xs (rule.oriented.take rule.shift)
      (rule.oriented.drop rule.shift)).mp
    simpa only [List.take_append_drop] using ho
  have he : eval xs rule.left * eval xs (rule.rotated.drop rule.splitAt) = 1 := by
    rw [Rule.left, ← eval_append, List.take_append_drop]
    exact hr
  rw [Rule.right, eval_inverse]
  exact eq_inv_of_mul_eq_one_left he

/-- Replace a matching subword by the other side of a rule and reduce the result. -/
def replace (rule : Rule) (position : ℕ) (word : SignedWord) : SignedWord :=
  FreeGroup.reduce (word.take position ++ rule.right ++ word.drop (position + rule.left.length))

/-- Check that the left side of a rule occurs at the specified position. -/
def ruleMatches (rule : Rule) (position : ℕ) (word : SignedWord) : Bool :=
  (word.drop position).take rule.left.length == rule.left

/-- A matching replacement preserves evaluation in every group satisfying the relators. -/
theorem replace_sound {G : Type*} [Group G] (xs : Fin 6 → G)
    (hrel : ∀ i, eval xs (relator i) = 1) (rule : Rule) (position : ℕ) (word : SignedWord)
    (hmatch : ruleMatches rule position word = true) :
    eval xs (replace rule position word) = eval xs word := by
  have hm : (word.drop position).take rule.left.length = rule.left := by
    simpa only [ruleMatches, beq_iff_eq] using hmatch
  have hw : word.take position ++ rule.left ++ word.drop (position + rule.left.length) = word := by
    calc
      _ = word.take position ++ (word.drop position).take rule.left.length ++
          (word.drop position).drop rule.left.length := by rw [hm, List.drop_drop]
      _ = word := by rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [replace, eval_reduce, eval_append, eval_append, ← rule.sound xs hrel,
    ← eval_append, ← eval_append, hw]

end PolyCounterexample.Certificate
