module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Basic

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

/-- Sum absolute coefficients of the nonrepresentative terms in one residual class. -/
def residualClassBudget (c : RawResidualClass) : ℚ :=
  ((c.terms.filter fun t ↦ t.word != c.representative).map fun t ↦ |t.coefficient|).sum

/-- Sum the nonrepresentative coefficient budgets over a list of residual classes. -/
def residualListBudget (cs : List RawResidualClass) : ℚ :=
  (cs.map residualClassBudget).sum

def residualClassZero (c : RawResidualClass) : Bool :=
  (c.terms.map RawResidualTerm.coefficient).sum == 0

def residualClassShort (c : RawResidualClass) : Bool :=
  c.terms.all fun t ↦ decide (t.path.length ≤ 13)

end PolyCounterexample.Blueprint.ShortWitness
