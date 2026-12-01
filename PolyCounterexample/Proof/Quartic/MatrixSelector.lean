module

public import PolyCounterexample.Proof.Quartic.SelectorEstimate
public import ThomGame.Analysis.NormalizedTraceBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

/-- The normalized matrix trace as a normalized tracial functional. -/
def matrixTracialFunctional (d : ℕ) [NeZero d] : NormalizedTracialFunctional (CMatrix d) where
  trace :=
    { toFun := ThomGame.Analysis.normalizedTrace
      map_add' := ThomGame.Analysis.normalizedTrace_add
      map_smul' := ThomGame.Analysis.normalizedTrace_smul }
  normalized := ThomGame.Analysis.normalizedTrace_one
  hermitian := ThomGame.Analysis.normalizedTrace_star
  positive X := by
    change 0 ≤ (ThomGame.Analysis.normalizedTrace (star X*X)).re
    rw [ThomGame.Analysis.normalizedTrace_gram,Complex.ofReal_re]
    positivity
  tracial := ThomGame.Analysis.normalizedTrace_mul_comm

theorem traceTwoNorm_matrix (X : CMatrix d) : traceTwoNorm (matrixTracialFunctional d) X = hsNorm X := by
  symm
  exact hsNorm_eq_sqrt_trace X

/-- Specialize the abstract selector estimate to normalized matrix Hilbert--Schmidt norms. -/
theorem matrix_selector_estimate (g : UnitaryMatrix d) (s : CMatrix d)
    (hs : star s = s) (hss : s^2 = 1) :
    hsNorm (g.val^5-1)^2 ≤ hsNorm (unitarySelector g.val s)^2+(5/2 : ℝ)*hsNorm (unitarySelector g.val s) := by
  have h := quartic_selector_estimate (CMatrix d) (matrixTracialFunctional d) g.val s
    g.prop.1 g.prop.2 hs hss
  simpa only [traceTwoNorm_matrix] using h

end PolyCounterexample.Quartic
