module

public import PolyCounterexample.Spec.FormalQuartic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Normed.Group.Rat

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic

/-- The free noncommutative rational polynomial algebra on two generators. -/
abbrev Polynomial2 := MultiPolynomial 2 ℚ

/-- The first noncommutative variable. -/
def X : Polynomial2 := multiVariable 0

/-- The second noncommutative variable. -/
def Y : Polynomial2 := multiVariable 1

/-- The original zero-eigenspace interpolation polynomial (B.3). -/
def corner : Polynomial2 := (-1/6:ℚ) • (((4:ℚ) • X-1)*((4:ℚ) • X-2)*((4:ℚ) • X-3))

/-- The quartic polynomial vanishing at the four distinguished eigenvalues. -/
def chi : Polynomial2 := (4:ℚ) • X*((4:ℚ) • X-1)*((4:ℚ) • X-2)*((4:ℚ) • X-3)

/-- The first-level path polynomial with exponent `a`. -/
def pathOne (a : ℕ) : Polynomial2 := (2^16:ℚ) • Y*((4:ℚ) • X)^a

/-- The second-level path polynomial indexed by two exponents. -/
def pathTwo (a b : ℕ) : Polynomial2 :=
  ((2^16:ℚ) • (pathOne a*Y)-((1:ℚ)^a+2^a+3^a) • (1:Polynomial2))*((4:ℚ) • X)^b

/-- The exponent pairs indexing the eight interpolation paths. -/
def exponents : Fin 8 → ℕ × ℕ := ![(0,0),(0,1),(1,0),(0,2),(1,1),(2,0),(1,2),(2,1)]

/-- Select an interpolation path by its finite index. -/
def path (i : Fin 8) : Polynomial2 := pathTwo (exponents i).1 (exponents i).2

/-- The polynomial associated with one entry of the payload matrix. -/
def cell (i k : Fin 8) : Polynomial2 := (2^16:ℚ) • (path i*Y*star (path k))

/-- The assignments (B.5)–(B.6), with Lean indices starting at zero. -/
def symbolReadout : Symbol → Polynomial2 :=
  ![cell 0 1,cell 0 2,cell 0 3,cell 0 4,cell 0 5,
    cell 1 2,cell 1 3,cell 1 4,cell 1 5,cell 2 3,
    cell 2 4,cell 2 5,cell 3 4,cell 3 5,cell 4 5,
    cell 0 0,cell 1 1,cell 2 2,cell 3 3,cell 4 4,cell 5 5,cell 0 6+cell 6 0]

/-- Read out a formal variable, taking adjoints in the middle coordinate block. -/
def formalReadout (i : Fin 37) : Polynomial2 :=
  if h : i.val < 15 then symbolReadout ⟨i.val,by omega⟩
  else if h' : i.val < 30 then star (symbolReadout ⟨i.val-15,by omega⟩)
  else symbolReadout ⟨i.val-15,by have := i.isLt; omega⟩

/-- The empty word is sent to e; each nonempty word is sent to the
alternating readout/corner product. This rule is not an algebra morphism. -/
def encodeWord (w : MultiWord 37) : Polynomial2 :=
  if w.toList.isEmpty then corner else FreeMonoid.lift (fun i => formalReadout i*corner) w

/-- Extend the word encoding linearly to formal integer polynomials. -/
def encode (p : FormalPolynomial) : Polynomial2 :=
  p.coeff.sum (fun w c => (c:ℚ) • encodeWord w)

/-- The Hermitian part of the encoded formal quartic polynomial. -/
def G : Polynomial2 := (1/2:ℚ) • (encode formalFFlat+star (encode formalFFlat))

/-- The symbolic coefficient scale used in the two-variable penalty. -/
def K : ℤ := 2^440*formalCoefficientBound

/-- The two-variable polynomial from (B.8). -/
def psi : Polynomial2 := (81:ℚ) • (1+(24:ℚ) • G+((24*(K:ℚ)) • chi)^2)

/-- The eight leaves, in the original lexicographic order. -/
def leaves : Fin 8 → ℕ × ℕ := ![(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2)]

/-- Evaluate interpolation monomials at the eight leaves. -/
def interpolationMatrix : Matrix (Fin 8) (Fin 8) ℚ := fun i j =>
  ((leaves j).1:ℚ)^(exponents i).1*((leaves j).2:ℚ)^(exponents i).2

end PolyCounterexample.TwoVariable
