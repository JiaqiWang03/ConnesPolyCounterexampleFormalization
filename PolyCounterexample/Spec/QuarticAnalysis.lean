module

public import ThomGame.Analysis.NormalizedTraceBounds

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis

/-- The quadratic majorant controlling the fourth moment of a product. -/
def productMajorant {d : ℕ} (A B : CMatrix d) : CMatrix d :=
  (1/2 : ℂ) • ((star A*A)^2+(star B*B)^2)

/-- The normalized Schatten 4-norm, using the ambient dimension as denominator. -/
def schattenFour {d : ℕ} (A : CMatrix d) : ℝ := Real.sqrt (hsNorm (star A*A))

/-- The trace identity comparing the product majorant with the fourth-moment residual. -/
def MajorantIdentity : Prop := ∀ (d : ℕ) [NeZero d] (A B : CMatrix d),
  (ThomGame.Analysis.normalizedTrace (productMajorant A B-star (A*B)*(A*B))).re =
    (1/2 : ℝ)*hsNorm (star A*A-B*star B)^2

/-- The four-factor trace estimate in the Hilbert–Schmidt and Schatten-four norms. -/
def FourFactorEstimate : Prop := ∀ (d : ℕ) [NeZero d] (B U E : Fin 4 → CMatrix d) (α β : ℝ),
  0 ≤ α → 0 ≤ β → (∀ i, B i = U i+E i) → (∀ i, matrixOpNorm (U i) ≤ 1) →
  (∀ i, hsNorm (E i) ≤ α) → (∀ i, schattenFour (E i) ≤ β) →
    ‖ThomGame.Analysis.normalizedTrace (B 0*B 1*B 2*B 3-U 0*U 1*U 2*U 3)‖ ≤
      4*α+6*α^2+4*α*β^2+β^4

end PolyCounterexample.Quartic
