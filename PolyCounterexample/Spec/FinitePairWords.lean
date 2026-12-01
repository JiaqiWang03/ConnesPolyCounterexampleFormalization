module

public import PolyCounterexample.Spec.FinitePairGroup
public import ThomGame.Finite.Words

@[expose] public section
namespace PolyCounterexample.FinitePair

open GroupData

/-- One scalar generator, r vector generators, and r central generators. -/
abbrev Alphabet (r : ℕ) := Option (Fin r ⊕ Fin r)

/-- A signed word in the scalar, vector, and central generators. -/
abbrev PairWord (r : ℕ) := ThomGame.Word (Alphabet r)

/-- The letter representing the scalar generator. -/
def scalarLetter {r : ℕ} : Alphabet r := none

/-- The letter representing the `i`-th vector generator. -/
def vectorLetter {r : ℕ} (i : Fin r) : Alphabet r := some (Sum.inl i)

/-- The letter representing the `i`-th central generator. -/
def centralLetter {r : ℕ} (i : Fin r) : Alphabet r := some (Sum.inr i)

/-- Positive generator powers encoding a vector of residues modulo five. -/
def coefficientBlock {r : ℕ} (letter : Fin r → Alphabet r) (v : Fin r → ZMod 5) : PairWord r :=
  (List.finRange r).flatMap (fun i => List.replicate (v i).val (letter i, true))

/-- The normal word has scalar factors first, then vector factors, then
central factors. The final exponent c-ab compensates for the scalar/vector crossing. -/
def normalWord {r : ℕ} (g : GroupData r) : PairWord r :=
  List.replicate g.scalar.val (scalarLetter, true) ++
    coefficientBlock vectorLetter g.vector ++
    coefficientBlock centralLetter (fun i => g.central i - g.scalar * g.vector i)

/-- Interpret an alphabet letter as a generator of the finite group. -/
def generator {r : ℕ} : Alphabet r → GroupData r
  | none => scalarRoot 1
  | some (Sum.inl i) => vectorRoot (Pi.single i 1)
  | some (Sum.inr i) => centralRoot (Pi.single i 1)

end PolyCounterexample.FinitePair
