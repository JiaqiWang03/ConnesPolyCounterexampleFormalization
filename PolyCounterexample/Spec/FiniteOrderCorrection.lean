module

public import ThomGame.Analysis.UnitaryHilbertSchmidt

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis

/-- Lemma 5.9, retaining Q and the original error constant one. -/
def FiniteOrderCorrection : Prop :=
  ∀ (d : ℕ) [NeZero d] (U Q : UnitaryMatrix d) (n : ℕ),
    n = 3 ∨ n = 6 → Q*Q = 1 → Q*U*Q = U⁻¹ →
    ∃ V : UnitaryMatrix d, V^n = 1 ∧ Q*V*Q = V⁻¹ ∧ unitaryDist U V ≤ unitaryLength (U^n)

end PolyCounterexample
