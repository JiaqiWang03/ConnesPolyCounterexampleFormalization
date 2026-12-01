module

public import PolyCounterexample.Spec.QuarticRawBounds
public import PolyCounterexample.Spec.QuarticSelector
public import PolyCounterexample.Spec.SignRounding

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis

/-- Evaluate a plain or adjoint letter in a dictionary-valued matrix tuple. -/
def dictionaryLetter {d : ℕ} (ys : Symbol → CMatrix d) (l : Letter) : CMatrix d :=
  if l.2 then star (ys l.1) else ys l.1

/-- Evaluate a short word in a dictionary-valued matrix tuple. -/
def dictionaryShort {d : ℕ} (ys : Symbol → CMatrix d) : ShortWord → CMatrix d
  | .one a => dictionaryLetter ys a
  | .two a b => dictionaryLetter ys a*dictionaryLetter ys b

/-- Lemma A.4 on unrestricted selfadjoint inputs, including the fixed +1
choice at zero for the seven selfadjoint coordinates. -/
def QuarticRounding : Prop := ∀ (d : ℕ) [NeZero d] (xs : Fin 37 → CMatrix d),
  (∀ j, star (xs j) = xs j) →
  0 ≤ quarticRho xs ∧
  (∀ LR ∈ quadraticEquations,
    hsNorm (matrixShort xs LR.1-matrixShort xs LR.2) ≤ Real.sqrt (quarticRho xs)) ∧
  hsNorm (evalGaussian xs selectorPolynomial) ≤ Real.sqrt (7/13 : ℝ)*Real.sqrt (quarticRho xs) ∧
  (∀ u, hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u)) ≤
    5*Real.sqrt (quarticRho xs)) ∧
  ∃ U : Symbol → UnitaryMatrix d,
    (∀ u, 15 ≤ u.val → (U u).val = Rounding.matrixSign (evalGaussian xs (dictionary u))) ∧
    (∀ u, 15 ≤ u.val → star (U u).val = (U u).val) ∧
    (∀ u, hsNorm (evalGaussian xs (dictionary u)-(U u).val) ≤ 5*Real.sqrt (quarticRho xs)) ∧
    (∀ u, schattenFour (evalGaussian xs (dictionary u)-(U u).val) ≤
      Real.sqrt 5*Real.sqrt (Real.sqrt (quarticRho xs))) ∧
    (∀ LR ∈ quadraticEquations,
      hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
        dictionaryShort (fun u => (U u).val) LR.2) ≤ 128*Real.sqrt (quarticRho xs)) ∧
    hsNorm (unitarySelector (U D.z).val (U D.sz).val) ≤ 128*Real.sqrt (quarticRho xs)

end PolyCounterexample.Quartic
