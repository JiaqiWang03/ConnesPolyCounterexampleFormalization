module

public import PolyCounterexample.Spec.FullRelations
public import PolyCounterexample.Spec.FiniteTransport

@[expose] public noncomputable section
namespace PolyCounterexample

open ThomGame.Analysis

namespace UnitaryReadout

variable {n : ℕ}

def r (t : UnitaryMatrix n) := t^2

def v (t : UnitaryMatrix n) := t^3

def y (x q : UnitaryMatrix n) := q*x*q

def z2 (t z : UnitaryMatrix n) := r t*z*(r t)⁻¹

def z3 (t z : UnitaryMatrix n) := (r t)⁻¹*z*r t

def aPlus (a t : UnitaryMatrix n) := r t*a*(r t)⁻¹

def b (a q : UnitaryMatrix n) := q*a*q

def c (x q : UnitaryMatrix n) := unitaryGroupCommutator x (y x q)

def d (x z : UnitaryMatrix n) := unitaryGroupCommutator x z

def ell (t q : UnitaryMatrix n) := r t*q

def eTemporary (x t z q : UnitaryMatrix n) := ell t q*(d x z)⁻¹*ell t q

def p (x t z q : UnitaryMatrix n) :=
  (d x z)⁻¹*eTemporary x t z q*d x z*(eTemporary x t z q)⁻¹

/-- The full dictionary (2.18), in the fixed alphabet of FullRelations. -/
def full (x a t z q : UnitaryMatrix n) : FullRelations.Generator → UnitaryMatrix n :=
  ![x, y x q, z, z2 t z, z3 t z, c x q,
    d x z, d x (z2 t z), d x (z3 t z),
    d (y x q) z, d (y x q) (z2 t z), d (y x q) (z3 t z),
    a, b a q, r t*b a q*(r t)⁻¹, aPlus a t,
    (r t)⁻¹*a*r t, (r t)⁻¹*b a q*r t, v t]

/-- The seventeen intermediate relators (5.5)–(5.10), with t^6 first. -/
def intermediate (x a t z q : UnitaryMatrix n) : Fin 17 → UnitaryMatrix n :=
  ![t^6, x^5, z^5,
    unitaryGroupCommutator t x, unitaryGroupCommutator a x,
    unitaryGroupCommutator z (z2 t z), unitaryGroupCommutator (c x q) x,
    unitaryGroupCommutator (d x z) x, unitaryGroupCommutator (d x z) z,
    unitaryGroupCommutator (d x z) (z2 t z),
    unitaryGroupCommutator a (b a q), unitaryGroupCommutator (b a q) (aPlus a t),
    (a*aPlus a t)*(b a q*aPlus a t*a)⁻¹,
    unitaryGroupCommutator a z, unitaryGroupCommutator a (z3 t z),
    (a*z2 t z*a⁻¹)*(p x t z q)⁻¹, unitaryGroupCommutator (v t) z]

/-- The fifteen retained tests at the unitary dictionary (2.17). -/
def retained (s a t z q : UnitaryMatrix n) : Fin 15 → UnitaryMatrix n :=
  let x := s*z*s
  ![t^6, (q*s)^3,
    unitaryGroupCommutator t x, unitaryGroupCommutator a x,
    unitaryGroupCommutator z (z2 t z), unitaryGroupCommutator (d x z) x,
    unitaryGroupCommutator (d x z) (z2 t z), z^5,
    unitaryGroupCommutator a (b a q), unitaryGroupCommutator (b a q) (aPlus a t),
    (a*aPlus a t)*(b a q*aPlus a t*a)⁻¹,
    unitaryGroupCommutator a z, unitaryGroupCommutator a (z3 t z),
    (a*z2 t z*a⁻¹)*(p x t z q)⁻¹, unitaryGroupCommutator (v t) z]

end UnitaryReadout

/-- Lemma 5.6: exact order six and the remaining sixteen tests imply all 97 defects. -/
def IntermediateRelationRecovery : Prop :=
  ∀ (n : ℕ) [NeZero n] (x a t z q : UnitaryMatrix n) (ε : ℝ),
    q*q = 1 → q*t*q = t⁻¹ → q*z*q = z⁻¹ → t^6 = 1 → 0 ≤ ε →
    (∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε) →
    FullRelations.Defects (UnitaryReadout.full x a t z q) ((2:ℝ)^13 * ε)

/-- The intermediate-system part of Lemma 5.7, before applying Lemma 5.6. -/
def RetainedToIntermediateRecovery : Prop :=
  ∀ (n : ℕ) [NeZero n] (s a t z q : UnitaryMatrix n) (ε : ℝ),
    s*s = 1 → q*q = 1 → q*t*q = t⁻¹ → q*z*q = z⁻¹ →
    t^6 = 1 → (q*s)^3 = 1 → 0 ≤ ε →
    (∀ i : Fin 15, unitaryLength (UnitaryReadout.retained s a t z q i) ≤ ε) →
    ∀ i : Fin 17, unitaryLength (UnitaryReadout.intermediate (s*z*s) a t z q i) ≤ 3*ε

/-- Seventeen intermediate equations recover all 98 equations (csimp:r17:lem:core). -/
def IntermediateRelationRecovery98 : Prop :=
  ∀ (n : ℕ) [NeZero n] (x a t z q : UnitaryMatrix n) (ε : ℝ),
    q*q = 1 → q*t*q = t⁻¹ → q*z*q = z⁻¹ → t^6 = 1 → 0 ≤ ε →
    (∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε) →
    FullRelations.Defects98 (UnitaryReadout.full x a t z q) ((2:ℝ)^13 * ε)

end PolyCounterexample
