module

public import PolyCounterexample.Proof.Certificates.WordDerivation

@[expose] public section
namespace PolyCounterexample.Certificate

open IntegerRelations ThomGame.Word

/-- Finite data with a total lookup function. Explicit bounds are checked at
every use. Generated balanced lookups avoid normalizing a huge array at once. -/
structure DataTable (α : Type*) where
  size : ℕ
  get : ℕ → α

/-- A word in a derivation forest, with its root, depth, and optional parent edge. -/
structure Node where
  word : SignedWord
  root : ℕ
  depth : ℕ
  edge : Option (ℕ × ℕ × ℕ)
  deriving Inhabited, DecidableEq

/-- Every edge is checked against an earlier node; no matrix equality oracle
enters the derivation. Root words and all steps are supplied as finite data. -/
def checkNode (rules : DataTable Rule) (roots : DataTable SignedWord) (nodes : DataTable Node)
    (i : ℕ) : Bool :=
  if hi : i < nodes.size then
    let node := nodes.get i
    match node.edge with
    | none => node.root < roots.size && node.depth == 0 &&
        node.word == roots.get node.root
    | some (parent, position, ruleIndex) =>
      if hp : parent < i then
        if hr : ruleIndex < rules.size then
          let previous := nodes.get parent
          let rule := rules.get ruleIndex
          ruleMatches rule position previous.word &&
            node.word == replace rule position previous.word &&
            node.root == previous.root && node.depth == previous.depth + 1
        else false
      else false
  else false

/-- Check a Boolean test on a consecutive range of natural numbers. -/
def checkRange (test : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkRange test start n && test (start + n)

/-- A successful range check implies the test holds at every index in the range. -/
theorem checkRange_sound (test : ℕ → Bool) (start count : ℕ)
    (h : checkRange test start count = true) :
    ∀ i, start ≤ i → i < start + count → test i = true := by
  induction count with
  | zero => intro i hlo hhi; omega
  | succ n ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro i hlo hhi
    by_cases he : i = start + n
    · simpa [he] using h.2
    · exact ih h.1 i hlo (by omega)

/-- Checked derivation nodes evaluate to their roots in every group satisfying the relators. -/
theorem forest_sound {G : Type*} [Group G] (xs : Fin 6 → G)
    (hrel : ∀ i, eval xs (relator i) = 1)
    (rules : DataTable Rule) (roots : DataTable SignedWord) (nodes : DataTable Node)
    (hchecks : ∀ i, i < nodes.size → checkNode rules roots nodes i = true) :
    ∀ i (hi : i < nodes.size),
      eval xs (nodes.get i).word = eval xs (roots.get (nodes.get i).root) ∧
        (nodes.get i).root < roots.size := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hc := hchecks i hi
    simp only [checkNode, dite_eq_left hi] at hc
    cases he : (nodes.get i).edge with
    | none =>
      simp only [he, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      exact ⟨congrArg (eval xs) hc.2, hc.1.1⟩
    | some edge =>
      obtain ⟨parent, position, ruleIndex⟩ := edge
      simp only [he] at hc
      split at hc
      next hp =>
        split at hc
        next hr =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨⟨hm, hw⟩, hroot⟩, _⟩ := hc
          have hrec := ih parent hp (Nat.lt_trans hp hi)
          constructor
          · calc
              eval xs (nodes.get i).word = eval xs (replace (rules.get ruleIndex) position
                (nodes.get parent).word) := congrArg (eval xs) hw
              _ = eval xs (nodes.get parent).word := replace_sound xs hrel _ _ _ hm
              _ = eval xs (roots.get (nodes.get parent).root) := hrec.1
              _ = eval xs (roots.get (nodes.get i).root) := by rw [hroot]
          · simpa only [hroot] using hrec.2
        next _ => simp at hc
      next _ => simp at hc

/-- Check that an indexed basis product is represented by its assigned derivation node and root. -/
def checkProduct (basis : DataTable SignedWord) (nodes : DataTable Node)
    (productNodes productClasses : DataTable ℕ) (i : ℕ) : Bool :=
  i < productNodes.size && i < productClasses.size && i < basis.size * basis.size &&
    productNodes.get i < nodes.size &&
    FreeGroup.reduce (inverse (basis.get (i / basis.size)) ++ basis.get (i % basis.size)) ==
      (nodes.get (productNodes.get i)).word &&
    (nodes.get (productNodes.get i)).root == productClasses.get i

/-- A checked basis product evaluates to the root word of its assigned residual class. -/
theorem product_sound {G : Type*} [Group G] (xs : Fin 6 → G)
    (hrel : ∀ i, eval xs (relator i) = 1)
    (rules : DataTable Rule) (roots basis : DataTable SignedWord) (nodes : DataTable Node)
    (productNodes productClasses : DataTable ℕ)
    (hchecks : ∀ i, i < nodes.size → checkNode rules roots nodes i = true)
    (i : ℕ) (hc : checkProduct basis nodes productNodes productClasses i = true) :
    (eval xs (basis.get (i / basis.size)))⁻¹ * eval xs (basis.get (i % basis.size)) =
      eval xs (roots.get (productClasses.get i)) := by
  simp only [checkProduct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hnode⟩, hword⟩, hroot⟩ := hc
  have hf := (forest_sound xs hrel rules roots nodes hchecks (productNodes.get i) hnode).1
  calc
    _ = eval xs (inverse (basis.get (i / basis.size)) ++ basis.get (i % basis.size)) := by
      rw [eval_append, eval_inverse]
    _ = eval xs (nodes.get (productNodes.get i)).word := by
      rw [← eval_reduce, hword]
    _ = eval xs (roots.get (nodes.get (productNodes.get i)).root) := hf
    _ = eval xs (roots.get (productClasses.get i)) := by rw [hroot]

end PolyCounterexample.Certificate
