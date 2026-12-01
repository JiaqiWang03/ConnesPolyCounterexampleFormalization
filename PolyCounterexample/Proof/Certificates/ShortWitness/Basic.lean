module

public import PolyCounterexample.Spec.SectionFourCertificate
public import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

open PolyCounterexample.Blueprint
open scoped BigOperators

/-- A word encoded as a list of signed generator indices. -/
abbrev RawWord := List ℤ

/-- Decode a signed integer as a generator index and orientation. -/
def RawWord.letter (s : ℤ) : Fin 6 × Bool :=
  (⟨s.natAbs.pred % 6, Nat.mod_lt _ (by decide)⟩, 0 ≤ s)

def RawWord.opposite (s : ℤ) : ℤ := if s = 0 then -1 else -s

/-- Interpret a raw word in the free group on the six certificate generators. -/
def RawWord.toGroup (w : RawWord) : CertificateWord :=
  FreeGroup.mk (w.map RawWord.letter)

def RawWord.ofLetter (s : Fin 6 × Bool) : ℤ :=
  if s.2 then s.1.val + 1 else -(s.1.val + 1)

def RawWord.reduce (w : RawWord) : RawWord :=
  (FreeGroup.reduce (w.map RawWord.letter)).map RawWord.ofLetter

def RawWord.inverse (w : RawWord) : RawWord := w.reverse.map RawWord.opposite

@[simp] theorem RawWord.letter_opposite (s : ℤ) :
    RawWord.letter (RawWord.opposite s) = ((RawWord.letter s).1, !(RawWord.letter s).2) := by
  by_cases h : s = 0
  · subst s
    decide
  · apply Prod.ext
    · simp [RawWord.letter, RawWord.opposite, h, Int.natAbs_neg]
    · by_cases hs : 0 ≤ s
      · have hs' : ¬0 ≤ -s := by omega
        simp [RawWord.letter, RawWord.opposite, h, hs, hs'] <;> omega
      · have hs' : 0 ≤ -s := by omega
        simp [RawWord.letter, RawWord.opposite, h, hs, hs'] <;> omega

@[simp] theorem RawWord.toGroup_nil : RawWord.toGroup [] = 1 := by
  rfl

@[simp] theorem RawWord.toGroup_append (u v : RawWord) :
    RawWord.toGroup (u ++ v) = RawWord.toGroup u * RawWord.toGroup v := by
  simp [RawWord.toGroup, FreeGroup.mul_mk]

@[simp] theorem RawWord.toGroup_inverse (w : RawWord) :
    RawWord.toGroup w.inverse = (RawWord.toGroup w)⁻¹ := by
  simp only [RawWord.toGroup, RawWord.inverse, ← FreeGroup.inv_mk, FreeGroup.invRev,
    List.map_reverse, List.map_map]
  congr 2
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  exact RawWord.letter_opposite s

@[simp] theorem RawWord.letter_ofLetter (s : Fin 6 × Bool) :
    RawWord.letter (RawWord.ofLetter s) = s := by
  rcases s with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

@[simp] theorem RawWord.toGroup_reduce (w : RawWord) :
    RawWord.toGroup w.reduce = RawWord.toGroup w := by
  simp only [RawWord.toGroup, RawWord.reduce, List.map_map]
  rw [show RawWord.letter ∘ RawWord.ofLetter = id from funext RawWord.letter_ofLetter]
  simpa using (FreeGroup.reduce.self (L := w.map RawWord.letter))

/-- A weighted finite list of integer coefficients used to form a certificate square. -/
structure RawSquare where
  weight : ℚ
  terms : List (RawWord × ℤ)

/-- Interpret the terms of a raw square as a finitely supported integer factor. -/
noncomputable def RawSquare.factor (q : RawSquare) : CertificateWord →₀ ℤ :=
  (q.terms.map fun (w, c) ↦ Finsupp.single w.toGroup c).sum

/-- Interpret a raw square as its weighted square in the certificate ring. -/
noncomputable def RawSquare.semantics (q : RawSquare) : CertificateRing :=
  q.weight • certificateSquare q.factor

/-- A conjugated relator, possibly inverted, in a raw derivation path. -/
structure RawRelatorFactor where
  conjugator : RawWord
  relator : Fin 15
  inverted : Bool

/-- Translate a raw relator factor, including the packet's relator ordering, to its semantics. -/
def RawRelatorFactor.semantics (s : RawRelatorFactor) : RelatorFactor :=
  -- The packet sorts the six commuting pairs lexicographically.
  let packetToLean : Fin 15 → Fin 15 := ![0, 3, 5, 2, 1, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  ⟨s.conjugator.toGroup, packetToLean s.relator, s.inverted⟩

/-- A residual term together with its derivation path to the class representative. -/
structure RawResidualTerm where
  word : RawWord
  coefficient : ℚ
  path : List RawRelatorFactor

/-- All residual terms sharing a matrix class, with a designated representative. -/
structure RawResidualClass where
  matrix : List ℤ
  representative : RawWord
  terms : List RawResidualTerm

/-- Evaluate all terms of a residual class in the certificate ring. -/
noncomputable def RawResidualClass.semantics (c : RawResidualClass) : CertificateRing :=
  (c.terms.map fun t ↦ MonoidAlgebra.single t.word.toGroup t.coefficient).sum

/-- Evaluate the relator-factor path attached to a residual term. -/
def RawResidualClass.pathSemantics (_c : RawResidualClass) (t : RawResidualTerm) :
    CertificateWord :=
  (t.path.map fun s ↦ s.semantics.word).prod

/-- Encode a special linear matrix by its nine entries in row-major order. -/
def matrixCode (g : Matrix.SpecialLinearGroup (Fin 3) ℤ) : List ℤ :=
  [g.1 0 0, g.1 0 1, g.1 0 2,
   g.1 1 0, g.1 1 1, g.1 1 2,
   g.1 2 0, g.1 2 1, g.1 2 2]

end PolyCounterexample.Blueprint.ShortWitness
