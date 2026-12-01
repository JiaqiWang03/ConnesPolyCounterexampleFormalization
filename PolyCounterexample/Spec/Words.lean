module

public import Mathlib.Algebra.Star.Free

@[expose] public section

/-! Literal words of (2.19)–(2.20). `Fin 6` is zero indexed: 0 represents X₁.
No involution relations are imposed on this free monoid. -/
namespace PolyCounterexample

abbrev Word := FreeMonoid (Fin 6)

instance : DecidableEq Word := inferInstanceAs (DecidableEq (List (Fin 6)))

instance (i : Fin 6) (w : Word) : Decidable (i ∈ w) :=
  inferInstanceAs (Decidable (i ∈ FreeMonoid.toList w))

def X1 : Word := [0]

def X2 : Word := [1]

def X3 : Word := [2]

def X4 : Word := [3]

def X5 : Word := [4]

def X6 : Word := [5]

/-- The signal word in the original polynomial. -/
def omega : Word :=
  X4 * X6 * X4 * X5 * (X6 * X4)^2 * X2 * X3 * (X4 * X6)^3 * X3 * X2 *
  (X4 * X6)^2 * X5 * X4 * X6 * X4 * X2 * X3 * (X4 * X6)^3 * X3 * X2

def u1 : Word := (X4 * X6)^6

def u2 : Word := (X6 * X1)^3

def u3 : Word := X4 * X6 * X1 * X5 * X6 * X1 * X6 * X4 * X1 * X6 * X5 * X1

def u4 : Word := X2 * X3 * X1 * X5 * X6 * X1 * X3 * X2 * X1 * X6 * X5 * X1

def u5 : Word := X5 * (X6 * X4)^2 * (X6 * X5 * X4 * X6 * X4)^2 * X5 * (X6 * X4)^2

def u6 : Word := X1 * X5 * X6 * (X1 * X6 * X5)^2 * (X1 * X5 * X6)^3 * (X1 * X6 * X5)^2

def u7 : Word := (X1 * X5 * X6)^2 * (X1 * X6 * X5)^2 * (X4 * X6)^2 * X5 * X4 * X6 * X4 *
  (X5 * X6 * X1)^2 * (X6 * X5 * X1)^2 * X4 * X6 * X4 * X5 * (X6 * X4)^2

def u8 : Word := (X5 * X6)^5

def u9 : Word := (X2 * X3 * X6)^2 * (X3 * X2 * X6)^2

def u10 : Word := (X6 * X2 * X3 * (X6 * X4)^2)^2 * (X6 * X3 * X2 * (X6 * X4)^2)^2

def u11 : Word := X2 * X3 * (X4 * X6)^2 * X2 * X3 * (X6 * X4)^2 * X3 * X2 *
  ((X4 * X6)^2 * X3 * X2 * X6)^2

def u12 : Word := X2 * X3 * X5 * X6 * X3 * X2 * X6 * X5

def u13 : Word := X2 * X3 * (X6 * X4)^2 * X5 * (X6 * X4)^2 * X6 * X3 * X2 *
  (X6 * X4)^2 * X6 * X5 * (X4 * X6)^2

def u14 : Word := X2 * X3 * (X4 * X6)^2 * X5 * X4 * X6 * X4 * X3 * X2 *
  (X4 * X6 * X4 * (X5 * X6 * X1)^2 * (X6 * X5 * X1)^2)^2 *
  (X4 * X6 * X4 * (X1 * X5 * X6)^2 * (X1 * X6 * X5)^2)^2

def u15 : Word := ((X4 * X6)^3 * X5)^2

/-- The fifteen relation words used as penalties, in their original order. -/
def penaltyWords : List Word :=
  [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]

/-- The signal word, its adjoint, and all penalty words with their adjoints. -/
def nonconstantWords : List Word :=
  [omega, star omega] ++ penaltyWords.flatMap (fun w => [w, star w])

/-- The empty word followed by all nonconstant support words. -/
def supportWords : List Word := 1 :: nonconstantWords

end PolyCounterexample
