module

public import PolyCounterexample.Spec.Quartic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The formal alphabet has fifteen complex letters, their fifteen
adjoints, and seven selfadjoint letters, in that order. -/
abbrev FormalPolynomial := MultiPolynomial 37 ℤ

/-- Place a plain, adjoint, or selfadjoint letter in the formal alphabet. -/
def formalIndex (l : Letter) : Fin 37 :=
  if h : l.1.val < 15 then
    if l.2 then ⟨l.1.val+15,by omega⟩ else ⟨l.1.val,by omega⟩
  else ⟨l.1.val+15,by have := l.1.isLt; omega⟩

/-- The formal variable associated with a letter. -/
def formalLetter (l : Letter) : FormalPolynomial := multiVariable (formalIndex l)

/-- Reverse the adjoint marker on a letter. -/
def oppositeLetter (l : Letter) : Letter := (l.1,!l.2)

/-- Interpret a word of length at most two in the formal alphabet. -/
def formalShort : ShortWord → FormalPolynomial
  | .one a => formalLetter a
  | .two a b => formalLetter a*formalLetter b

/-- Reverse a short word and replace every letter by its adjoint. -/
def formalShortAdj : ShortWord → FormalPolynomial
  | .one a => formalLetter (oppositeLetter a)
  | .two a b => formalLetter (oppositeLetter b)*formalLetter (oppositeLetter a)

/-- The formal norm majorant with denominator-clearing factor 28. -/
def formalNorm28 : ShortWord → FormalPolynomial
  | .one a => (28:ℤ) • (formalLetter (oppositeLetter a)*formalLetter a)
  | .two a b => (14:ℤ) • ((formalLetter (oppositeLetter a)*formalLetter a)^2+
      (formalLetter (oppositeLetter b)*formalLetter b)^2)

/-- The formal majorant associated with one quadratic equation. -/
def formalMajorant28 (LR : ShortWord × ShortWord) : FormalPolynomial :=
  formalNorm28 LR.1+formalNorm28 LR.2-(28:ℤ) •
    (formalShortAdj LR.1*formalShort LR.2+formalShortAdj LR.2*formalShort LR.1)

/-- Twice the literal selector (B.1), with integer coefficients. -/
def formalSelector2 : FormalPolynomial :=
  let z := formalLetter (plain D.z)
  let zs := formalLetter (dagger D.z)
  (4:ℤ) • z^2+(4:ℤ) • zs^2+(4:ℤ) • z+(4:ℤ) • zs-
    (3:ℤ) • (zs*z+z*zs)-(10:ℤ) • formalLetter (plain D.sz)

/-- The denominator-cleared formal penalty polynomial. -/
def formalQ28 : FormalPolynomial :=
  (quadraticEquations.map formalMajorant28).sum+(13:ℤ) • formalSelector2^2+
    (14:ℤ) • (penalizedSymbols.map (fun u =>
      (1-formalLetter (dagger u)*formalLetter (plain u))^2)).sum+
    (650:ℤ) • (1-formalLetter (plain D.sz)^2)^2

/-- The degree-four signal monomial in the formal alphabet. -/
def formalSignal : FormalPolynomial :=
  formalLetter (dagger D.z2)*formalLetter (plain D.W)*
    formalLetter (plain D.z2)*formalLetter (plain D.W)

/-- The adjoint of the formal signal monomial, written in reverse order. -/
def formalSignalAdj : FormalPolynomial :=
  formalLetter (plain D.W)*formalLetter (dagger D.z2)*
    formalLetter (plain D.W)*formalLetter (plain D.z2)

/-- The symbolic scale multiplying the formal penalty. -/
def formalScale : ℤ := 2^(4*J+124)

/-- The formal quartic polynomial with integer coefficients. -/
def formalFFlat : FormalPolynomial := -1+formalSignal+formalSignalAdj+formalScale • formalQ28

/-- The explicit upper bound on the formal coefficient norm. -/
def formalCoefficientBound : ℤ := 3+4930*2^(4*J+126)

/-- Expand formal variables into the primitive Gaussian-integer coordinates. -/
def formalPrimitiveCoordinates (i : Fin 37) : Polynomial37 :=
  if h : i.val < 15 then dictionary ⟨i.val,by omega⟩
  else if h' : i.val < 30 then star (dictionary ⟨i.val-15,by omega⟩)
  else dictionary ⟨i.val-15,by have := i.isLt; omega⟩

/-- Expansion into the original selfadjoint primitive coordinates. -/
def formalPrimitiveExpansion : FormalPolynomial →ₐ[ℤ] Polynomial37 :=
  multiEval formalPrimitiveCoordinates

end PolyCounterexample.Quartic
