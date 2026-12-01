module

public import PolyCounterexample.Solution.DegreeMinimality
public import PolyCounterexample.Solution.QuarticMatrixPositive
public import PolyCounterexample.Solution.QuarticNegative
public import PolyCounterexample.Solution.QuarticStructure
public import PolyCounterexample.Solution.TwoVariableMatrixPositive
public import PolyCounterexample.Solution.TwoVariableNegative
public import PolyCounterexample.Solution.TwoVariableStructure

@[expose] public section
namespace PolyCounterexample.Checked

/-- The quartic example's structure, matrix positivity, negativity, and degree minimality. -/
theorem quartic_intro :
    Quartic.QuarticStructure ∧ Quartic.QuarticMatrixPositive ∧ Quartic.QuarticNegative ∧
      (∀ n, DegreeThreeMinimality n) :=
  ⟨quartic_structure, quartic_matrix_positive, quartic_negative, degree_three_minimality⟩

/-- The two-variable example's structure, matrix positivity, and operator negativity. -/
theorem two_variables :
    TwoVariable.TwoVariableStructure ∧ TwoVariable.TwoVariableMatrixPositive ∧
      TwoVariable.TwoVariableOperatorNegative :=
  ⟨two_variable_structure, two_variable_matrix_positive, two_variable_negative⟩

end PolyCounterexample.Checked
