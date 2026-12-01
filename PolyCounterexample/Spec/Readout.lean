module

public import PolyCounterexample.Spec.Words

@[expose] public section
namespace PolyCounterexample.Readout

def s : Word := X1

def q : Word := X6

def a : Word := X2 * X3

def t : Word := X4 * X6

def z : Word := X5 * X6

def x : Word := s * z * s

def r : Word := t ^ 2

def v : Word := t ^ 3

def z2 : Word := r * z * star r

def z3 : Word := star r * z * r

def aPlus : Word := r * a * star r

def b : Word := q * a * q

def commutator (u v : Word) : Word := u * v * star u * star v

def d : Word := commutator x z

def ell : Word := r * q

def e2 : Word := ell * star d * ell

def p : Word := star d * e2 * d * star e2

def W : Word := a * v * star a

def signal : Word := star z2 * W * z2 * W

/-- The retained relation relators, in the order of (2.17).
For a crossing `L = R`, this list uses `L * R*`. -/
def relators : List Word :=
  [t ^ 6, (q * s) ^ 3, commutator t x, commutator a x,
    commutator z z2, commutator d x, commutator d z2, z ^ 5,
    commutator a b, commutator b aPlus,
    a * aPlus * star (b * aPlus * a),
    commutator a z, commutator a z3,
    a * z2 * star a * star p, commutator v z]

end PolyCounterexample.Readout

namespace PolyCounterexample

/-- Select one of the fifteen readout relators by its finite index. -/
def retainedRelator (i : Fin 15) : Word :=
  Readout.relators.get ⟨i.val, by simp [Readout.relators]⟩

/-- Select one of the fifteen original penalty words by its finite index. -/
def retainedPenalty (i : Fin 15) : Word :=
  penaltyWords.get ⟨i.val, by simp [penaltyWords]⟩

end PolyCounterexample
