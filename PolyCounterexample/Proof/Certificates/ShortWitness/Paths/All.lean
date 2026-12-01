module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Residual
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check00
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check01
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check02
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check03
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check04
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check05
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check06
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check07
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check08
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check09
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check10
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check11
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check12
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check13
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check14
public import PolyCounterexample.Proof.Certificates.ShortWitness.Paths.Check15

@[expose] public section
namespace PolyCounterexample.Blueprint.ShortWitness

theorem residualPaths_checked : rawResidualClasses.all residualPathsCheck = true := by
  simp only [rawResidualClasses, List.all_append, residualPaths00.1, residualPaths01.1, residualPaths02.1, residualPaths03.1, residualPaths04.1, residualPaths05.1, residualPaths06.1, residualPaths07.1, residualPaths08.1, residualPaths09.1, residualPaths10.1, residualPaths11.1, residualPaths12.1, residualPaths13.1, residualPaths14.1, residualPaths15.1, Bool.and_self]

theorem residualWords_reduced : rawResidualClasses.all residualReducedCheck = true := by
  simp only [rawResidualClasses, List.all_append, residualPaths00.2, residualPaths01.2, residualPaths02.2, residualPaths03.2, residualPaths04.2, residualPaths05.2, residualPaths06.2, residualPaths07.2, residualPaths08.2, residualPaths09.2, residualPaths10.2, residualPaths11.2, residualPaths12.2, residualPaths13.2, residualPaths14.2, residualPaths15.2, Bool.and_self]

end PolyCounterexample.Blueprint.ShortWitness
