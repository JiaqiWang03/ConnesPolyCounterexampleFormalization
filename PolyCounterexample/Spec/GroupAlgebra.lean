module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G : Type*} [Group G]

/-- The complex group algebra of `G`. -/
abbrev GroupAlgebra (G : Type*) [Group G] := MonoidAlgebra ℂ G

/-- The coefficient of the identity in the complex group algebra. -/
def groupTrace (p : GroupAlgebra G) : ℂ := p.coeff 1

/-- Conjugate coefficients and invert the group elements. -/
def groupAdjoint (p : GroupAlgebra G) : GroupAlgebra G :=
  .ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) (p.coeff.mapRange star (star_zero ℂ)))

/-- Include group elements as basis vectors of the complex group algebra. -/
def groupUnit : G →* GroupAlgebra G := MonoidAlgebra.of ℂ G

end PolyCounterexample.GroupModel
