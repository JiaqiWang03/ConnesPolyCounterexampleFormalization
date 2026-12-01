module

public import PolyCounterexample.Proof.OperatorAlgebra.FiniteAlgebra
public import PolyCounterexample.Proof.Algebra.TracialRoundingBounds

@[expose] public noncomputable section
namespace PolyCounterexample.OperatorRounding

/-- Lemma 5.8 in an arbitrary concrete finite tracial von Neumann algebra.
The sign is the actual kernel-projection construction, including sign(0)=1.
Neither a spectral sign nor a Hölder estimate is supplied as a hypothesis. -/
def FiniteSignRounding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ (M : VonNeumannAlgebra H) (τ : NormalizedTracialFunctional M.toStarSubalgebra)
    (N m : ℕ) (X : Fin N → M.toStarSubalgebra) (w : Fin m → List (Fin N))
    (hX : ∀ j, IsSelfAdjoint (X j)),
    (∀ j, ‖X j‖ ≤ 1) → (∀ j, ∃ k, j ∈ w k) →
    let q := finiteRoundingPenalty τ X w
    let S := fun j => algebraSign M (X j) (hX j)
    0 ≤ q ∧
    (∀ j, star (S j) = S j ∧ S j*S j = 1) ∧
    (∀ j, traceTwoNorm τ (X j-S j) ≤ Real.sqrt (q/2)) ∧
    (∀ k, traceTwoNorm τ (1-finiteEvalWord X (w k)) ≤ Real.sqrt q) ∧
    (∀ (L : ℕ), (∀ k, (w k).length ≤ L) → ∀ k,
      traceTwoNorm τ (1-finiteEvalWord S (w k)) ≤ (1+(L:ℝ)/Real.sqrt 2)*Real.sqrt q)

end PolyCounterexample.OperatorRounding
