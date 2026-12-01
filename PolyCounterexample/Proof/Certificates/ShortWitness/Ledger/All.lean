module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check00
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check01
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check02
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check03
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check04
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check05
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check06
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check07
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check08
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check09
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check10
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check11
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check12
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check13
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check14
public import PolyCounterexample.Proof.Certificates.ShortWitness.Ledger.Check15

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

theorem residualListBudget_append (a b : List RawResidualClass) :
    residualListBudget (a ++ b) = residualListBudget a + residualListBudget b := by
  simp [residualListBudget]

/-- The coefficient budget excludes precisely the chosen representative of each row. -/
theorem residualLedger_budget : residualListBudget rawResidualClasses = shortCertificateBudget := by
  simp only [rawResidualClasses, residualListBudget_append, residualLedger00.1, residualLedger01.1, residualLedger02.1, residualLedger03.1, residualLedger04.1, residualLedger05.1, residualLedger06.1, residualLedger07.1, residualLedger08.1, residualLedger09.1, residualLedger10.1, residualLedger11.1, residualLedger12.1, residualLedger13.1, residualLedger14.1, residualLedger15.1]
  norm_num [shortCertificateBudget]

theorem residualLedger_zero : rawResidualClasses.all residualClassZero = true := by
  simp only [rawResidualClasses, List.all_append, residualLedger00.2.1, residualLedger01.2.1, residualLedger02.2.1, residualLedger03.2.1, residualLedger04.2.1, residualLedger05.2.1, residualLedger06.2.1, residualLedger07.2.1, residualLedger08.2.1, residualLedger09.2.1, residualLedger10.2.1, residualLedger11.2.1, residualLedger12.2.1, residualLedger13.2.1, residualLedger14.2.1, residualLedger15.2.1, Bool.and_self]

theorem residualLedger_short : rawResidualClasses.all residualClassShort = true := by
  simp only [rawResidualClasses, List.all_append, residualLedger00.2.2, residualLedger01.2.2, residualLedger02.2.2, residualLedger03.2.2, residualLedger04.2.2, residualLedger05.2.2, residualLedger06.2.2, residualLedger07.2.2, residualLedger08.2.2, residualLedger09.2.2, residualLedger10.2.2, residualLedger11.2.2, residualLedger12.2.2, residualLedger13.2.2, residualLedger14.2.2, residualLedger15.2.2, Bool.and_self]

end PolyCounterexample.Blueprint.ShortWitness
