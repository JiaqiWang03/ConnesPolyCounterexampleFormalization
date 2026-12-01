module

public import ThomGame.Finite.Words

@[expose] public section
namespace PolyCounterexample.IntegerRelations

open ThomGame.Word

abbrev SignedWord := ThomGame.Word (Fin 6)

def u12 : SignedWord := generator 0

def u13 : SignedWord := generator 1

def u21 : SignedWord := generator 2

def u23 : SignedWord := generator 3

def u31 : SignedWord := generator 4

def u32 : SignedWord := generator 5

/-- The fifteen integer-action equations (2.8), in row/column, crossing,
and braid order. These are separate from the fifteen polynomial penalties. -/
def relators : List SignedWord :=
  [commutator u12 u13, commutator u21 u31,
   commutator u21 u23, commutator u12 u32,
   commutator u31 u32, commutator u13 u23,
   equation (u12 ++ u23) (u13 ++ u23 ++ u12),
   equation (u13 ++ u32) (u12 ++ u32 ++ u13),
   equation (u21 ++ u13) (u23 ++ u13 ++ u21),
   equation (u23 ++ u31) (u21 ++ u31 ++ u23),
   equation (u31 ++ u12) (u32 ++ u12 ++ u31),
   equation (u32 ++ u21) (u31 ++ u21 ++ u32),
   equation (u12 ++ inverse u21 ++ u12) (inverse u21 ++ u12 ++ inverse u21),
   equation (u13 ++ inverse u31 ++ u13) (inverse u31 ++ u13 ++ inverse u31),
   equation (u23 ++ inverse u32 ++ u23) (inverse u32 ++ u23 ++ inverse u32)]

/-- Select one of the fifteen integer-action relators by its finite index. -/
def relator (i : Fin 15) : SignedWord :=
  relators.get ⟨i.val, by simp [relators]⟩

end PolyCounterexample.IntegerRelations
