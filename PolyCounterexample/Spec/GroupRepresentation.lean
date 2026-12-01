module

public import PolyCounterexample.Proof.OperatorAlgebra.GroupVonNeumann

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

variable {G H : Type*} [Group G] [Group H]

/-- Extend a group homomorphism linearly to the complex group algebras. -/
def groupAlgebraMap (f : G →* H) : GroupAlgebra G →ₐ[ℂ] GroupAlgebra H :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ f

/-- Realize the group algebra on ℓ²(H) along a specified group inclusion. -/
def groupRegularAlong (f : G →* H) :
    GroupAlgebra G →ₐ[ℂ] (GroupHilbert H →L[ℂ] GroupHilbert H) :=
  regularAlgebra.comp (groupAlgebraMap f)

end PolyCounterexample.GroupModel
