module

public import PolyCounterexample.Spec.FiniteRelations
public import PolyCounterexample.Spec.IntegerRelations
public import PolyCounterexample.Spec.RigidityParameters

@[expose] public section
namespace PolyCounterexample.FullRelations

open ThomGame.Word ThomGame.Analysis

/-- Five basic entries, seven commutator entries, six actions, and v. -/
abbrev Generator := Fin 19

abbrev SignedWord := ThomGame.Word Generator

/-- Embed a generator of the finite system into the full alphabet. -/
def finiteGenerator (g : FiniteRelations.Generator) : Generator := ⟨g.val, by omega⟩

/-- Embed one of the six integer-action generators into the full alphabet. -/
def actionGenerator (i : Fin 6) : Generator := ⟨12 + i.val, by omega⟩

/-- The additional reflection generator. -/
def v : Generator := 18

def x : Generator := finiteGenerator FiniteRelations.x

def y : Generator := finiteGenerator FiniteRelations.y

def z (i : Fin 3) : Generator := finiteGenerator (FiniteRelations.z i)

def d (i : Fin 3) : Generator := finiteGenerator (FiniteRelations.d i)

def e (i : Fin 3) : Generator := finiteGenerator (FiniteRelations.e i)

/-- The action order is U12,U13,U21,U23,U31,U32, as in IntegerRelations. -/
def actionPair (i : Fin 6) : Fin 3 × Fin 3 :=
  ![(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)] i

def basic (i : Fin 5) : Generator := ![x, y, z 0, z 1, z 2] i

/-- Equation (2.9), with the smaller index first. -/
def targetWord (i : Fin 6) : SignedWord :=
  let p := actionPair i
  let a := min p.1 p.2
  let b := max p.1 p.2
  [(d a, false), (e b, true), (d a, true), (e b, false)]

/-- An equality between signed words in the full 19-generator alphabet. -/
structure Equation where
  left : SignedWord
  right : SignedWord
  deriving DecidableEq

/-- Transport an equation from the finite subsystem to the full alphabet. -/
def finiteEquation (r : FiniteRelations.Equation) : Equation :=
  ⟨r.left.map (fun p => (finiteGenerator p.1, p.2)),
    r.right.map (fun p => (finiteGenerator p.1, p.2))⟩

/-- Integer equations are written as their equivalent relator = 1. -/
def integerEquation (r : IntegerRelations.SignedWord) : Equation :=
  ⟨r.map (fun p => (actionGenerator p.1, p.2)), []⟩

/-- Each action has exactly five equations: four fixed basic entries and
the image of z_j specified by the common compression target. -/
def compressionEquation (i : Fin 6) (g : Fin 5) : Equation :=
  ⟨generator (actionGenerator i) ++ generator (basic g),
    (if basic g = z (actionPair i).2 then targetWord i else generator (basic g)) ++
      generator (actionGenerator i)⟩

/-- Require the reflection generator to commute with one basic entry. -/
def centralizationEquation (g : Fin 5) : Equation :=
  ⟨generator v ++ generator (basic g), generator (basic g) ++ generator v⟩

/-- All 97 equations (2.6)–(2.10), with a single common alphabet. -/
def equations : List Equation :=
  FiniteRelations.equations.map finiteEquation ++
  IntegerRelations.relators.map integerEquation ++
  (List.finRange 6).flatMap (fun i => (List.finRange 5).map (compressionEquation i)) ++
  (List.finRange 5).map centralizationEquation

/-- A uniform upper bound on the defect of every one of the 97 relations. -/
def Defects {n : ℕ} (U : Generator → UnitaryMatrix n) (ε : ℝ) : Prop :=
  ∀ r ∈ equations, unitaryDist (eval U r.left) (eval U r.right) ≤ ε

/-- The last central relation in the revised full system. -/
def involutionEquation : Equation := ⟨generator v ++ generator v, []⟩

/-- The 97 original equations together with the reflection involution. -/
def equations98 : List Equation := equations ++ [involutionEquation]

/-- Closed error bound for each word equation (def:approxsolution). -/
def Defects98 {n : ℕ} (U : Generator → UnitaryMatrix n) (ε : ℝ) : Prop :=
  ∀ r ∈ equations98, unitaryDist (eval U r.left) (eval U r.right) ≤ ε

/-- A uniform strict upper bound on the defect of every original relation. -/
def StrictDefects {n : ℕ} (U : Generator → UnitaryMatrix n) (ε : ℝ) : Prop :=
  ∀ r ∈ equations, unitaryDist (eval U r.left) (eval U r.right) < ε

/-- Restrict a full unitary tuple to the finite-system generators. -/
def finiteTuple {n : ℕ} (U : Generator → UnitaryMatrix n) := U ∘ finiteGenerator

/-- Restrict a full unitary tuple to the six integer-action generators. -/
def actionTuple {n : ℕ} (U : Generator → UnitaryMatrix n) := U ∘ actionGenerator

end PolyCounterexample.FullRelations

namespace PolyCounterexample

open ThomGame.Analysis

/-- Theorem 5.2, with exactly the original 97 input equations and tolerance. -/
def ReflectionEstimate : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : FullRelations.Generator → UnitaryMatrix n) (ε : ℝ),
    0 < ε → ε < RigidityParameters.relationTolerance →
    star (U FullRelations.v).val = (U FullRelations.v).val →
    FullRelations.StrictDefects U ε →
    let h := (U (FullRelations.z 1)).val
    let u := (U (FullRelations.actionGenerator 0)).val
    let W := u * (U FullRelations.v).val * star u
    hsNorm (h * W - W * h) ≤ 5 * NormalizationParameters.output

/-- Reflection for arbitrary unitaries satisfying the 98 closed bounds (thm:gate). -/
def ReflectionEstimate98 : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : FullRelations.Generator → UnitaryMatrix n) (ε : ℝ),
    0 < ε → ε < RigidityParameters.relationTolerance → FullRelations.Defects98 U ε →
    let h := (U (FullRelations.z 1)).val
    let u := (U (FullRelations.actionGenerator 0)).val
    let W := u * (U FullRelations.v).val * star u
    hsNorm (h * W - W * h) ≤ 5 * NormalizationParameters.output

end PolyCounterexample
