module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

/-- Check that each term's path evaluates to its comparison with the class representative. -/
def residualPathsCheck (c : RawResidualClass) : Bool :=
  c.terms.all fun t ↦ decide (c.pathSemantics t =
    c.representative.toGroup⁻¹ * t.word.toGroup)

/-- Check that residual words are reduced and their coefficients are nonzero. -/
def residualReducedCheck (c : RawResidualClass) : Bool :=
  c.terms.all fun t ↦ decide (t.word.reduce = t.word) && decide (t.coefficient ≠ 0)

end PolyCounterexample.Blueprint.ShortWitness
