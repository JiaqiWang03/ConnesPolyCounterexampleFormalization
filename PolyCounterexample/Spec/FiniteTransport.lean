module

public import PolyCounterexample.Spec.IntegerRelations
public import ThomGame.Analysis.UnitaryHilbertSchmidt

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis ThomGame.Word

/-- The multiplicative commutator `aba⁻¹b⁻¹` of two unitaries. -/
def unitaryGroupCommutator {n : ℕ} (a b : UnitaryMatrix n) : UnitaryMatrix n := a*b*a⁻¹*b⁻¹

/-- The normalized Hilbert–Schmidt norm of the additive commutator. -/
def unitaryMatrixCommutatorNorm {n : ℕ} (a b : UnitaryMatrix n) : ℝ :=
  hsNorm (a.val*b.val-b.val*a.val)

/-- Lemma 5.3 with additive outer brackets and multiplicative inner braces. -/
def CommutatorTransportEstimate : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b c : UnitaryMatrix n),
    unitaryMatrixCommutatorNorm (unitaryGroupCommutator a c) b ≤
      2 * unitaryMatrixCommutatorNorm b c +
      2 * unitaryMatrixCommutatorNorm (unitaryGroupCommutator a b) a +
      unitaryMatrixCommutatorNorm (unitaryGroupCommutator a b) c

/-- Bounds on the twelve nonbraid integer relators. -/
def IntegerNonBraidDefects {n : ℕ} (U : Fin 6 → UnitaryMatrix n) (ε : ℝ) : Prop :=
  ∀ i : Fin 15, i.val < 12 → unitaryLength (eval U (IntegerRelations.relator i)) ≤ ε

/-- The three generator pairs occurring in the recovered braid relations. -/
def integerBraidPair (i : Fin 3) : Fin 6 × Fin 6 := ![(0,2), (1,4), (3,5)] i

/-- Lemma 5.4: all three braids follow from the original twelve nonbraid equations. -/
def IntegerBraidRecovery : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Fin 6 → UnitaryMatrix n) (ε : ℝ),
    0 ≤ ε → IntegerNonBraidDefects U ε → ∀ i : Fin 3,
    let p := integerBraidPair i
    unitaryDist (U p.1 * (U p.2)⁻¹ * U p.1)
      ((U p.2)⁻¹ * U p.1 * (U p.2)⁻¹) ≤ 27*ε

/-- Lemma 5.5. In the PDF the adjoint is on U23: K23 = U23* U32. -/
def IntegerFiveStepTransport : Prop :=
  ∀ (n : ℕ) [NeZero n] (U : Fin 6 → UnitaryMatrix n) (ε : ℝ),
    0 ≤ ε → IntegerNonBraidDefects U ε →
    let K := (U 3)⁻¹ * U 5
    unitaryDist (K * U 2 * K⁻¹) (U 4) ≤ 5*ε

end PolyCounterexample
