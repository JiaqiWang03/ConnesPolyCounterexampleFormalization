module

public import PolyCounterexample.Proof.Spectral.FiniteFifthPowers
public import PolyCounterexample.Proof.Spectral.ApproximateFiniteOrder
public import PolyCounterexample.Spec.FinitePairWords
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FinitePair

open Certificate ThomGame.Analysis ThomGame.Word

/-- Scalar, vector, and central generators for a class-two pair input. -/
structure Input (r : ℕ) (G : Type*) where
  scalar : G
  vector : Fin r → G
  central : Fin r → G

namespace Input

variable {r : ℕ} {G : Type*} [Group G]

/-- Interpret every alphabet letter using the corresponding input generator. -/
def generator (V : Input r G) : Alphabet r → G
  | none => V.scalar
  | some (Sum.inl i) => V.vector i
  | some (Sum.inr i) => V.central i

/-- Only the explicit finite class-two equations used in collection of words. -/
structure Defects (L : InvariantLength G) (V : Input r G) (ε : ℝ) : Prop where
  scalar_fifth : L.value (V.scalar ^ 5) ≤ ε
  vector_fifth : ∀ i, L.value (V.vector i ^ 5) ≤ ε
  central_fifth : ∀ i, L.value (V.central i ^ 5) ≤ ε
  vectors_commute : ∀ i j, L.dist (V.vector i * V.vector j) (V.vector j * V.vector i) ≤ ε
  centrals_commute : ∀ i j, L.dist (V.central i * V.central j) (V.central j * V.central i) ≤ ε
  central_scalar : ∀ i, L.dist (V.central i * V.scalar) (V.scalar * V.central i) ≤ ε
  central_vector : ∀ i j, L.dist (V.central i * V.vector j) (V.vector j * V.central i) ≤ ε
  crossing : ∀ i, L.dist (V.scalar * V.vector i) (V.central i * V.vector i * V.scalar) ≤ ε

end Input

end PolyCounterexample.FinitePair

namespace PolyCounterexample.FiniteRelations

open Certificate ThomGame.Analysis ThomGame.Word FinitePair

variable {n : ℕ} (U : Generator → UnitaryMatrix n) (ε : ℝ) (h : Defects U ε)

include h in
theorem equation_length_defect (r : Equation) (hr : r ∈ equations) :
    (matrixInvariantLength n).dist (eval U r.left) (eval U r.right) ≤ ε := by
  have hh := h r hr
  rw [unitaryDist_eq_length] at hh
  exact hh

include h in
theorem commute_equation_defect (a b : Generator) (hr : commuteEquation a b ∈ equations) :
    (matrixInvariantLength n).dist (U a * U b) (U b * U a) ≤ ε := by
  have hh := equation_length_defect U ε h _ hr
  simpa [commuteEquation, eval, FreeGroup.lift_mk] using hh

include h in
theorem crossing_equation_defect (a b q : Generator) (hr : crossingEquation a b q ∈ equations) :
    (matrixInvariantLength n).dist (U a * U b) (U q * U b * U a) ≤ ε := by
  have hh := equation_length_defect U ε h _ hr
  simpa [crossingEquation, eval, FreeGroup.lift_mk, mul_assoc] using hh

include h in
theorem power_equation_defect (a : Generator) (hr : powerEquation a ∈ equations) :
    (matrixInvariantLength n).value (U a ^ 5) ≤ ε := by
  have hh := equation_length_defect U ε h _ hr
  simpa only [powerEquation, eval_replicate, eval_nil,
    InvariantLength.dist_one_right] using hh

include h in
theorem commute_either_defect (a b : Generator) (hε : 0 ≤ ε)
    (hr : a = b ∨ commuteEquation a b ∈ equations ∨ commuteEquation b a ∈ equations) :
    (matrixInvariantLength n).dist (U a * U b) (U b * U a) ≤ ε := by
  rcases hr with rfl | hr | hr
  · simpa only [InvariantLength.dist_self] using hε
  · exact commute_equation_defect U ε h a b hr
  · rw [InvariantLength.dist_comm]
    exact commute_equation_defect U ε h b a hr

/-- Select one of the two rank-three pairs from the finite presentation. -/
def vectorPairInput (useX : Bool) : Input 3 (UnitaryMatrix n) where
  scalar := U (if useX then x else y)
  vector := fun i => U (z i)
  central := fun i => U (if useX then d i else e i)

def vectorCrossingIndex (useX : Bool) (i : Fin 3) : Fin 7 :=
  ⟨if useX then i.val + 1 else i.val + 4, by split <;> omega⟩

include h in
theorem vectorPairInput_defects (hε : 0 ≤ ε) (useX : Bool) :
    Input.Defects (matrixInvariantLength n) (vectorPairInput U useX) (17 * ε) := by
  have hsmall : ε ≤ 17 * ε := by linarith
  have hb (a : Generator) (ha : powerEquation a ∈ equations) :=
    (power_equation_defect U ε h a ha).trans hsmall
  have hcomm (a b : Generator)
      (hr : a = b ∨ commuteEquation a b ∈ equations ∨ commuteEquation b a ∈ equations) :=
    (commute_either_defect U ε h a b hε hr).trans hsmall
  constructor
  · apply hb
    have hm : ∀ useX : Bool, powerEquation (if useX then x else y) ∈ equations := by decide
    exact hm useX
  · intro i
    apply hb
    have hm : ∀ i : Fin 3, powerEquation (z i) ∈ equations := by decide
    exact hm i
  · intro i
    have hh := finite_commutator_fifth_powers U ε h (vectorCrossingIndex useX i)
    have he : crossingQ (vectorCrossingIndex useX i) = (if useX then d i else e i) := by
      cases useX <;> apply Fin.ext <;> simp [crossingQ, vectorCrossingIndex, d, e] <;> omega
    simpa only [he, vectorPairInput, matrixInvariantLength] using hh
  · intro i j
    apply hcomm
    have hm : ∀ i j : Fin 3, z i = z j ∨ commuteEquation (z i) (z j) ∈ equations ∨
        commuteEquation (z j) (z i) ∈ equations := by decide
    exact hm i j
  · intro i j
    apply hcomm
    have hm : ∀ useX : Bool, ∀ i j : Fin 3,
        (if useX then d i else e i) = (if useX then d j else e j) ∨
        commuteEquation (if useX then d i else e i) (if useX then d j else e j) ∈ equations ∨
        commuteEquation (if useX then d j else e j) (if useX then d i else e i) ∈ equations := by decide
    exact hm useX i j
  · intro i
    apply hcomm
    right
    left
    have hm : ∀ useX : Bool, ∀ i : Fin 3,
        commuteEquation (if useX then d i else e i) (if useX then x else y) ∈ equations := by decide
    exact hm useX i
  · intro i j
    apply hcomm
    right
    left
    have hm : ∀ useX : Bool, ∀ i j : Fin 3,
        commuteEquation (if useX then d i else e i) (z j) ∈ equations := by decide
    exact hm useX i j
  · intro i
    apply (crossing_equation_defect U ε h _ _ _ ?_).trans hsmall
    have hm : ∀ useX : Bool, ∀ i : Fin 3,
        crossingEquation (if useX then x else y) (z i) (if useX then d i else e i) ∈ equations := by decide
    exact hm useX i

/-- The rank-one pair uses the independent entries x, y, c. -/
def scalarPairInput : Input 1 (UnitaryMatrix n) where
  scalar := U x
  vector := fun _ => U y
  central := fun _ => U c

include h in
theorem scalarPairInput_defects (hε : 0 ≤ ε) :
    Input.Defects (matrixInvariantLength n) (scalarPairInput U) (17 * ε) := by
  have hsmall : ε ≤ 17 * ε := by linarith
  constructor
  · exact (power_equation_defect U ε h x (by decide)).trans hsmall
  · intro i
    exact (power_equation_defect U ε h y (by decide)).trans hsmall
  · intro i
    have hh := finite_commutator_fifth_powers U ε h 0
    have he : crossingQ 0 = c := by decide
    rw [he] at hh
    exact hh
  · intro i j
    simpa only [scalarPairInput, InvariantLength.dist_self] using (by positivity : 0 ≤ 17 * ε)
  · intro i j
    simpa only [scalarPairInput, InvariantLength.dist_self] using (by positivity : 0 ≤ 17 * ε)
  · intro i
    exact (commute_equation_defect U ε h c x (by decide)).trans hsmall
  · intro i j
    exact (commute_equation_defect U ε h c y (by decide)).trans hsmall
  · intro i
    exact (crossing_equation_defect U ε h x y c (by decide)).trans hsmall

end PolyCounterexample.FiniteRelations
