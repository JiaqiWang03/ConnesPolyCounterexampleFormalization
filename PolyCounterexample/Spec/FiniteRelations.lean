module

public import ThomGame.Finite.Words
public import ThomGame.Analysis.UnitaryHilbertSchmidt
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.FiniteRelations

open ThomGame.Word

abbrev Generator := Fin 12

abbrev SignedWord := ThomGame.Word Generator

def x : Generator := 0

def y : Generator := 1

def z (i : Fin 3) : Generator := ⟨2 + i.val, by omega⟩

def c : Generator := 5

def d (i : Fin 3) : Generator := ⟨6 + i.val, by omega⟩

def e (i : Fin 3) : Generator := ⟨9 + i.val, by omega⟩

/-- An equality between two signed generator words. -/
structure Equation where
  left : SignedWord
  right : SignedWord
  deriving DecidableEq

/-- The equation asserting that two generators commute. -/
def commuteEquation (a b : Generator) : Equation :=
  ⟨[(a, true), (b, true)], [(b, true), (a, true)]⟩

/-- The crossing relation `ab = qba`. -/
def crossingEquation (a b q : Generator) : Equation :=
  ⟨[(a, true), (b, true)], [(q, true), (b, true), (a, true)]⟩

/-- The equation asserting that a generator has order dividing five. -/
def powerEquation (a : Generator) : Equation := ⟨List.replicate 5 (a, true), []⟩

/-- The three unordered pairs within an indexed triple. -/
def withinPairs (f : Fin 3 → Generator) : List (Generator × Generator) :=
  [(f 0, f 1), (f 0, f 2), (f 1, f 2)]

/-- Exactly the 35 commutations in (2.6), in the displayed families. -/
def commutationPairs : List (Generator × Generator) :=
  withinPairs z ++ withinPairs d ++ withinPairs e ++ [(c, x), (c, y)] ++
    (List.finRange 3).flatMap (fun i => [(d i, x), (e i, y)]) ++
    (List.finRange 3).flatMap (fun i =>
      (List.finRange 3).flatMap (fun j => [(d i, z j), (e i, z j)]))

def crossingA (i : Fin 7) : Generator := if i.val ≤ 3 then x else y

def crossingB (i : Fin 7) : Generator :=
  if i.val = 0 then y else z ⟨(i.val - 1) % 3, Nat.mod_lt _ (by decide)⟩

def crossingQ (i : Fin 7) : Generator := ⟨5 + i.val, by omega⟩

def basicEntries : List Generator := [x, y, z 0, z 1, z 2]

/-- The complete 47 equations (2.6)-(2.7). They constrain twelve
independent unitary entries, including seven initially independent commutators. -/
def equations : List Equation :=
  commutationPairs.map (fun p => commuteEquation p.1 p.2) ++
    (List.finRange 7).map (fun i => crossingEquation (crossingA i) (crossingB i) (crossingQ i)) ++
    basicEntries.map powerEquation

/-- A uniform upper bound on the defect of every finite relation. -/
def Defects {n : ℕ} (U : Generator → ThomGame.Analysis.UnitaryMatrix n) (ε : ℝ) : Prop :=
  ∀ r ∈ equations, ThomGame.Analysis.unitaryDist (eval U r.left) (eval U r.right) ≤ ε

/-- The list (3.5), with repetitions and the specified increasing order. -/
def averagingWords : List SignedWord :=
  (List.replicate 25 ((List.range 5).map (fun a => List.replicate a (x, true)))).flatten ++
    (List.replicate 25 ((List.range 5).map (fun a => List.replicate a (y, true)))).flatten ++
    (List.range 5).flatMap (fun a => (List.range 5).flatMap (fun b =>
      (List.range 5).map (fun c => List.replicate a (z 0, true) ++
        List.replicate b (z 1, true) ++ List.replicate c (z 2, true))))

end PolyCounterexample.FiniteRelations
