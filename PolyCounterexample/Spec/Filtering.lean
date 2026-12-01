module

public import ThomGame.Analysis.MatrixLazyMarkov
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis

/-- The least natural exponent whose power of two is at least `s`.
The equivalence with the paper's minimum is proved in `FilteringDecay`. -/
def dyadicCeil (s : ℝ) : ℕ := Nat.clog 2 ⌈s⌉₊

/- The exact choices (3.14)–(3.15). Real parameters extend the rational
choices without changing their values. No feasibility assumptions are fields. -/
namespace FilteringParameters

/-- The spectral lower-bound parameter `κ = λ / 2`. -/
def kappa (lam : ℝ) : ℝ := lam / 2

/-- The scalar-gap parameter from (3.14). -/
def c (lam : ℝ) : ℝ := (kappa lam)^2 / 2^28

/-- The reduced spectral parameter `κ' = κ / 1024`. -/
def kappaPrime (lam : ℝ) : ℝ := kappa lam / 1024

/-- The first Markov iteration count in (3.14). -/
def N (lam theta : ℝ) : ℕ := ⌈1 / c lam⌉₊ * dyadicCeil (16 / theta)

/-- The block-approximation radius determined by `N` and `theta`. -/
def r (lam theta : ℝ) : ℝ := theta / (16 * N lam theta)

/-- The quadratic constant `C₀` in the filtering estimates. -/
def C0 (lam : ℝ) : ℝ := 2^20 / (kappa lam)^2

/-- The basic dimension-dependent filtering constant. -/
def K0 (m : ℕ) (lam : ℝ) : ℝ := 4 * m + 256 * m / kappaPrime lam

/-- The constant controlling the parameter `b`. -/
def Kb (m : ℕ) (lam : ℝ) : ℝ := 72 * K0 m lam + 128 * m

/-- The constant controlling the parameter `gamma`. -/
def Kgamma (m : ℕ) (lam : ℝ) : ℝ := 3 * 2^19 / (kappa lam)^2 * K0 m lam + 112 * m

/-- The lower spectral-scale parameter `b`. -/
def b (m : ℕ) (lam theta : ℝ) : ℝ := (r lam theta)^2 / (8 * Kb m lam)

/-- The auxiliary cutoff `a`, capped at `1 / 4`. -/
def a (m : ℕ) (lam theta : ℝ) : ℝ := min (1 / 4) ((r lam theta)^2 / (512 * m))

/-- The dyadic time parameter appearing in `gamma`. -/
def t (m : ℕ) (lam theta : ℝ) : ℕ := ⌈(192 / b m lam theta)^2⌉₊

/-- The compound lower bound `gamma` from (3.14). -/
def gamma (m : ℕ) (lam theta : ℝ) : ℝ :=
  min (1 / 4) (min ((kappa lam)^2 / 2^20)
    (min ((r lam theta)^2 / (8 * Kgamma m lam))
      (min (b m lam theta / 2^22)
        (a m lam theta * b m lam theta / (168 * 2^(8 * t m lam theta))))))

/-- The intermediate cutoff `v`, capped at `1 / 2`. -/
def v (m : ℕ) (lam theta : ℝ) : ℝ :=
  min (1 / 2) (min ((r lam theta)^2 / (128 * m * C0 lam))
    (min ((r lam theta)^2 / (128 * m)) ((gamma m lam theta)^8 / 3)))

/-- The squared intermediate cutoff `α = v²`. -/
def alpha (m : ℕ) (lam theta : ℝ) : ℝ := (v m lam theta)^2

/-- The final filtering tolerance `beta`. -/
def beta (m : ℕ) (lam theta : ℝ) : ℝ :=
  min (theta / 16) ((alpha m lam theta)^2 / 64)

/-- The corrected Markov iteration count `L`. -/
def L (m : ℕ) (lam theta : ℝ) : ℕ :=
  max (N lam theta) ⌈2 / (kappa lam * beta m lam theta)⌉₊

/-- The residual-energy budget at time `L`. -/
def mu (m : ℕ) (lam theta : ℝ) : ℝ :=
  (beta m lam theta)^2 / (4 * (L m lam theta : ℝ)^2)

/-- The squared contraction ratio used to choose the cutoff time. -/
def rho (lam : ℝ) : ℝ := ((1 - lam) / (1 - kappa lam))^2

/-- The cutoff iteration count in the exponential tail estimate. -/
def mcut (m : ℕ) (lam theta : ℝ) : ℕ :=
  ⌈1 / (1 - rho lam)⌉₊ * dyadicCeil (2 / (kappa lam * mu m lam theta))

/-- The spectral-defect allowance before normalization by `C + 1`. -/
def delta (m : ℕ) (lam theta : ℝ) : ℝ :=
  kappa lam * mu m lam theta * (1 - kappa lam)^(2 * mcut m lam theta) / 2

/-- The input tolerance from (3.15), capped at one. -/
def epsilon (m : ℕ) (lam C theta : ℝ) : ℝ :=
  min 1 (delta m lam theta / (C + 1))

end FilteringParameters

/-- The Markov defect `I - T` associated with a unitary tuple. -/
def matrixMarkovDefect {d m : ℕ} (U : Fin m → UnitaryMatrix d) :
    CMatrix d →ₗ[ℂ] CMatrix d := LinearMap.id - matrixLazyMarkov U

/-- The normalized trace energy associated with the Markov defect. -/
def matrixMarkovEnergy {d m : ℕ} (U : Fin m → UnitaryMatrix d) (X : CMatrix d) : ℝ :=
  (normalizedTrace (star X * matrixMarkovDefect U X)).re

/-- The spectral input (3.17) uses the actual matrix operator norm. -/
def MatrixSpectralInput {d m : ℕ} (U : Fin m → UnitaryMatrix d) (lam δ : ℝ) : Prop :=
  ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
    -δ ≤ (normalizedTrace (star X *
      (matrixMarkovDefect U (matrixMarkovDefect U X) -
        (lam : ℂ) • matrixMarkovDefect U X))).re

/-- Lemma 3.4. The two uniform norm estimates are expressed pointwise
on every operator-norm contraction, equivalently to the ∞→2 bounds. -/
def SpectralFilteringEstimate : Prop :=
  ∀ (d m : ℕ) [NeZero d] [NeZero m] (U : Fin m → UnitaryMatrix d)
    (lam C theta ε : ℝ), 0 < lam → lam < 1 → 0 ≤ C → 0 < theta → theta < 1 →
    0 ≤ ε → ε ≤ FilteringParameters.epsilon m lam C theta →
    MatrixSpectralInput U lam (C * ε) →
    ∀ X : CMatrix d, matrixOpNorm X ≤ 1 →
      let κ := FilteringParameters.kappa lam
      let β := FilteringParameters.beta m lam theta
      let μ := FilteringParameters.mu m lam theta
      let N := FilteringParameters.N lam theta
      let L := FilteringParameters.L m lam theta
      hsNorm (X - (matrixLazyMarkov U ^ L) X) ≤ Real.sqrt (matrixMarkovEnergy U X / κ) + β / 2 ∧
      matrixMarkovEnergy U ((matrixLazyMarkov U ^ L) X) ≤ μ + (1 - κ)^(2 * L) ∧
      μ + (1 - κ)^(2 * L) ≤ β^2 / 2 ∧
      hsNorm ((matrixLazyMarkov U ^ N) X - (matrixLazyMarkov U ^ L) X) ≤ β / 2 + theta / 16 ∧
      hsNorm ((matrixLazyMarkov U ^ (2 * N)) X - (matrixLazyMarkov U ^ N) X) ≤ β / 2 + theta / 16

end PolyCounterexample
