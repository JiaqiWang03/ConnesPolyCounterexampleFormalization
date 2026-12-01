module

public import PolyCounterexample.Proof.Algebra.ExactGroupRelations

@[expose] public noncomputable section
namespace PolyCounterexample.Checked

open GroupModel

/-- The original polynomial has trace −1 at the specified six elements of Λ. -/
theorem group_negative : groupTrace (eval (fun j => groupUnit (sixTuple j)) f) = -1 :=
  concrete_polynomial_negative

end PolyCounterexample.Checked
