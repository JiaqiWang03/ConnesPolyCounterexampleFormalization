module

public import PolyCounterexample.Spec.RelationRecovery

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis

/-- Lemma 5.7: the actual fifteen retained tests recover the full 97 tests. -/
def RetainedFullRecovery : Prop :=
  ∀ (n : ℕ) [NeZero n] (s a t z q : UnitaryMatrix n) (ε : ℝ),
    s*s = 1 → q*q = 1 → q*t*q = t⁻¹ → q*z*q = z⁻¹ →
    t^6 = 1 → (q*s)^3 = 1 → 0 ≤ ε →
    (∀ i : Fin 15, unitaryLength (UnitaryReadout.retained s a t z q i) ≤ ε) →
    FullRelations.Defects (UnitaryReadout.full (s*z*s) a t z q) (3*(2:ℝ)^13*ε)

/-- Both conclusions from the fifteen retained equations (csimp:r3:recoverthree). -/
def RetainedFullRecovery98 : Prop :=
  ∀ (n : ℕ) [NeZero n] (s a t z q : UnitaryMatrix n) (ε : ℝ),
    s*s = 1 → q*q = 1 → q*t*q = t⁻¹ → q*z*q = z⁻¹ →
    t^6 = 1 → (q*s)^3 = 1 → 0 ≤ ε →
    (∀ i : Fin 15, unitaryLength (UnitaryReadout.retained s a t z q i) ≤ ε) →
    FullRelations.Defects98 (UnitaryReadout.full (s*z*s) a t z q) (3*(2:ℝ)^13*ε) ∧
    ∀ i : Fin 17, unitaryLength (UnitaryReadout.intermediate (s*z*s) a t z q i) ≤ 3*ε

end PolyCounterexample
