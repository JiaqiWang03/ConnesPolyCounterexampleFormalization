module

public import PolyCounterexample.Proof.Algebra.MultiStar
public import PolyCounterexample.Spec.Polynomial
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

/-- The free algebra on 37 generators with Gaussian-integer coefficients. -/
abbrev Polynomial37 := MultiPolynomial 37 GaussianInt

/-- The 22 symbols of the quartic dictionary. -/
abbrev Symbol := Fin 22

/-- A dictionary symbol together with a marker for its adjoint. -/
abbrev Letter := Symbol × Bool

namespace D

def x : Symbol := 0

def z : Symbol := 1

def z2 : Symbol := 2

def z3 : Symbol := 3

def a : Symbol := 4

def b : Symbol := 5

def aPlus : Symbol := 6

def d : Symbol := 7

def e2 : Symbol := 8

def p : Symbol := 9

def Cd : Symbol := 10

def Cp : Symbol := 11

def t : Symbol := 12

def r : Symbol := 13

def Ca : Symbol := 14

def q : Symbol := 15

def v : Symbol := 16

def ell : Symbol := 17

def s : Symbol := 18

def sz : Symbol := 19

def W : Symbol := 20

def j : Symbol := 21

end D

/-- The imaginary unit in the Gaussian integers. -/
def imaginaryUnit : GaussianInt := ⟨0,1⟩

/-- The `j`-th primitive variable in the quartic free algebra. -/
def T (j : Fin 37) : Polynomial37 := multiVariable j

/-- Combine two real primitive coordinates into one complex coordinate. -/
def complexCoordinate (j k : Fin 37) : Polynomial37 := T j+imaginaryUnit • T k

/-- The exact dictionaries (A.1) and (A.2), in the displayed order. -/
def dictionary : Symbol → Polynomial37 :=
  ![complexCoordinate 0 1,complexCoordinate 2 3,complexCoordinate 4 5,complexCoordinate 6 7,
    complexCoordinate 8 9,complexCoordinate 10 11,complexCoordinate 12 13,complexCoordinate 14 15,
    complexCoordinate 16 17,complexCoordinate 18 19,complexCoordinate 20 21,complexCoordinate 22 23,
    complexCoordinate 24 25,complexCoordinate 26 27,complexCoordinate 28 29,
    T 30,T 31,T 32,T 33,T 34,T 35,T 36]

/-- Mark a dictionary symbol as plain rather than adjoint. -/
def plain (k : Symbol) : Letter := (k,false)

/-- Mark a dictionary symbol as adjoint. -/
def dagger (k : Symbol) : Letter := (k,true)

/-- A dictionary word of length one or two. -/
inductive ShortWord where
  | one : Letter → ShortWord
  | two : Letter → Letter → ShortWord
  deriving DecidableEq

/-- Interpret a plain or adjoint letter in the primitive coordinates. -/
def letterPolynomial (l : Letter) : Polynomial37 := if l.2 then star (dictionary l.1) else dictionary l.1

/-- Interpret a short dictionary word as a product of primitive polynomials. -/
def shortPolynomial : ShortWord → Polynomial37
  | .one a => letterPolynomial a
  | .two a b => letterPolynomial a*letterPolynomial b

open ShortWord D in
/-- The thirty-one binomial equations on page 38. -/
def quadraticEquations : List (ShortWord × ShortWord) :=
  [(one (plain r),two (plain t) (plain t)),
   (one (plain v),two (plain t) (plain r)),
   (two (plain q) (plain t),two (dagger t) (plain q)),
   (two (plain q) (plain z),two (dagger z) (plain q)),
   (two (plain b) (plain q),two (plain q) (plain a)),
   (two (plain aPlus) (plain r),two (plain r) (plain a)),
   (two (plain z2) (plain r),two (plain r) (plain z)),
   (two (plain r) (plain z3),two (plain z) (plain r)),
   (one (plain ell),two (plain r) (plain q)),
   (one (plain Cd),two (plain x) (plain z)),
   (two (plain Cd) (dagger x),two (plain d) (plain z)),
   (two (plain e2) (plain ell),two (plain ell) (dagger d)),
   (one (plain Cp),two (dagger d) (plain e2)),
   (two (plain Cp) (plain d),two (plain p) (plain e2)),
   (two (plain a) (plain z2),two (plain p) (plain a)),
   (two (plain v) (plain z),two (plain z) (plain v)),
   (two (plain t) (plain x),two (plain x) (plain t)),
   (two (plain a) (plain x),two (plain x) (plain a)),
   (two (plain z) (plain z2),two (plain z2) (plain z)),
   (two (plain d) (plain x),two (plain x) (plain d)),
   (two (plain d) (plain z2),two (plain z2) (plain d)),
   (two (plain a) (plain b),two (plain b) (plain a)),
   (two (plain b) (plain aPlus),two (plain aPlus) (plain b)),
   (one (plain Ca),two (plain b) (plain aPlus)),
   (two (plain a) (plain aPlus),two (plain Ca) (plain a)),
   (two (plain a) (plain z),two (plain z) (plain a)),
   (two (plain a) (plain z3),two (plain z3) (plain a)),
   (two (plain W) (plain a),two (plain a) (plain v)),
   (two (plain x) (plain s),two (plain s) (plain z)),
   (two (plain j) (plain q),two (plain q) (plain s)),
   (two (plain j) (plain s),two (plain s) (plain q))]

/-- Fourteen times N, avoiding rational coefficients in the primitive alphabet. -/
def norm14 : ShortWord → Polynomial37
  | .one a => (14 : ℤ) • (star (letterPolynomial a)*letterPolynomial a)
  | .two a b => (7 : ℤ) • ((star (letterPolynomial a)*letterPolynomial a)^2+
      (star (letterPolynomial b)*letterPolynomial b)^2)

/-- The majorant associated with one quadratic equation. -/
def majorant14 (LR : ShortWord × ShortWord) : Polynomial37 :=
  norm14 LR.1+norm14 LR.2-(14 : ℤ) •
    (star (shortPolynomial LR.1)*shortPolynomial LR.2+star (shortPolynomial LR.2)*shortPolynomial LR.1)

/-- The primitive selector polynomial used in the quartic penalty. -/
def selectorPolynomial : Polynomial37 := T 2^2-(7 : ℤ) • T 3^2+(4 : ℤ) • T 2-(5 : ℤ) • T 34

/-- The six dictionary symbols subject to separate unitarity penalties. -/
def penalizedSymbols : List Symbol := [D.Cd,D.Cp,D.r,D.Ca,D.v,D.ell]

/-- Exactly 14 Q♭ from (A.5), expanded only in the small integer weights. -/
def q14 : Polynomial37 :=
  (quadraticEquations.map majorant14).sum+(26 : ℤ) • selectorPolynomial^2+
    (7 : ℤ) • (penalizedSymbols.map (fun u => (1-star (dictionary u)*dictionary u)^2)).sum+
    (325 : ℤ) • (1-dictionary D.sz^2)^2

/-- The degree-four signal monomial in the primitive dictionary. -/
def quarticSignal : Polynomial37 :=
  star (dictionary D.z2)*dictionary D.W*dictionary D.z2*dictionary D.W

/-- The signal-plus-penalty polynomial at an arbitrary integer scale. -/
def flatPolynomial (m : ℤ) : Polynomial37 := -1+quarticSignal+star quarticSignal+m • q14

/-- Ω♭/14, kept symbolic just as J and M are. -/
def quarticScale : ℤ := 2^(4*J+125)

/-- The scale relating the normalized penalty `quarticRho` to `fFlat`. -/
def omegaFlat : ℤ := 7*2^(4*J+126)

/-- The original quartic polynomial at the symbolic scale `quarticScale`. -/
def fFlat : Polynomial37 := flatPolynomial quarticScale

end PolyCounterexample.Quartic
