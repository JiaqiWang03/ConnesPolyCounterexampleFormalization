module

public import PolyCounterexample.Spec.QuarticEvaluation
public import PolyCounterexample.Spec.QuarticAnalysis

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ}

/-- Evaluate a dictionary letter on a matrix tuple. -/
def matrixLetter (xs : Fin 37 → CMatrix d) (l : Letter) : CMatrix d := evalGaussian xs (letterPolynomial l)

/-- Evaluate a short dictionary word on a matrix tuple. -/
def matrixShort (xs : Fin 37 → CMatrix d) (w : ShortWord) : CMatrix d := evalGaussian xs (shortPolynomial w)

/-- The norm-balance contribution of a short word to the energy. -/
def balanceEnergy (xs : Fin 37 → CMatrix d) : ShortWord → ℝ
  | .one _ => 0
  | .two a b => 7*hsNorm (star (matrixLetter xs a)*matrixLetter xs a-
      matrixLetter xs b*star (matrixLetter xs b))^2

/-- The residual and balance energy associated with one quadratic equation. -/
def residualEnergy (xs : Fin 37 → CMatrix d) (LR : ShortWord × ShortWord) : ℝ :=
  14*hsNorm (matrixShort xs LR.1-matrixShort xs LR.2)^2+balanceEnergy xs LR.1+balanceEnergy xs LR.2

/-- The total matrix energy encoded by the quartic penalty polynomial. -/
def quarticEnergy (xs : Fin 37 → CMatrix d) : ℝ :=
  (quadraticEquations.map (residualEnergy xs)).sum+
  26*hsNorm (evalGaussian xs selectorPolynomial)^2+
  7*(penalizedSymbols.map (fun u => hsNorm (1-star (evalGaussian xs (dictionary u))*
    evalGaussian xs (dictionary u))^2)).sum+
  325*hsNorm (1-(evalGaussian xs (dictionary D.sz))^2)^2

/-- The normalized trace of `q14`, divided by its normalizing factor 14. -/
def quarticRho (xs : Fin 37 → CMatrix d) : ℝ :=
  (ThomGame.Analysis.normalizedTrace (evalGaussian xs q14)).re/14

end PolyCounterexample.Quartic
