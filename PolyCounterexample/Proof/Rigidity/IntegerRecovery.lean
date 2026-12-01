module

public import PolyCounterexample.Proof.Rigidity.IntegerRecoveryWords
public import PolyCounterexample.Proof.Rigidity.FiniteTransport
import Mathlib.Tactic

@[expose] public noncomputable section
set_option maxHeartbeats 800000

namespace PolyCounterexample.Rigidity

open ThomGame.Analysis ThomGame.Word Certificate

/-- The three intermediate integer tests recover the twelve nonbraid tests
by exact dihedral conjugacy, without increasing the defect. -/
theorem integer_nonbraid_from_intermediate {n : ℕ} (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (ht : t^6 = 1) (hq : q*q = 1) (hqt : q*t*q = t⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε) :
    IntegerNonBraidDefects (FullRelations.actionTuple (UnitaryReadout.full x a t z q)) ε := by
  let L := matrixInvariantLength n
  have hord := readout_finite_orders t q hq hqt ht
  have hseed (j : Fin 3) : L.value (eval (DihedralWords.substitution a (t^2) q) (DihedralWords.seed j)) ≤ ε := by
    fin_cases j
    · simpa [L, matrixInvariantLength, DihedralWords.seed, DihedralWords.actionWord,
        DihedralWords.substitution, ThomGame.Word.commutator, inverse, FreeGroup.invRev,
        eval, FreeGroup.lift_mk, unitaryGroupCommutator, UnitaryReadout.intermediate,
        UnitaryReadout.b, mul_assoc, mul_inv_rev] using h 10 (by decide)
    · simpa [L, matrixInvariantLength, DihedralWords.seed, DihedralWords.actionWord,
        DihedralWords.substitution, ThomGame.Word.commutator, inverse, FreeGroup.invRev,
        eval, FreeGroup.lift_mk, unitaryGroupCommutator, UnitaryReadout.intermediate,
        UnitaryReadout.b, UnitaryReadout.aPlus, UnitaryReadout.r, mul_assoc, mul_inv_rev] using h 11 (by decide)
    · simpa [L, matrixInvariantLength, DihedralWords.seed, DihedralWords.actionWord,
        DihedralWords.substitution, equation, inverse, FreeGroup.invRev,
        eval, FreeGroup.lift_mk, unitaryGroupCommutator, UnitaryReadout.intermediate,
        UnitaryReadout.b, UnitaryReadout.aPlus, UnitaryReadout.r, mul_assoc, mul_inv_rev] using h 12 (by decide)
  have ha : (fun k => eval (DihedralWords.substitution a (t^2) q) (DihedralWords.actionWord k)) =
      FullRelations.actionTuple (UnitaryReadout.full x a t z q) := by
    funext k
    fin_cases k <;> simp [DihedralWords.actionWord, DihedralWords.substitution,
      eval, FreeGroup.lift_mk, FullRelations.actionTuple, FullRelations.actionGenerator,
      UnitaryReadout.full, UnitaryReadout.b, UnitaryReadout.aPlus, UnitaryReadout.r, mul_assoc]
  have he := DihedralWords.nonbraid_from_seeds a (t^2) q hord.1 hq hord.2.2.1 L ε hseed
  rw [ha] at he
  exact he

/-- The twelve nonbraid defects imply all fifteen integer defects with constant 27. -/
theorem all_integer_relations_of_nonbraid {n : ℕ} [NeZero n] (U : Fin 6 → UnitaryMatrix n)
    {ε : ℝ} (hε : 0 ≤ ε) (h : IntegerNonBraidDefects U ε) :
    ∀ i : Fin 15, unitaryLength (eval U (IntegerRelations.relator i)) ≤ 27*ε := by
  have hb := integer_braid_recovery n U ε hε h
  intro i
  by_cases hi : i.val < 12
  · exact (h i hi).trans (by linarith)
  have hm : i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases hm with rfl | rfl | rfl
  · have he := hb 0
    dsimp only at he
    rw [unitaryDist_eq_length] at he
    simpa [integerBraidPair, IntegerRelations.relator, IntegerRelations.relators,
      IntegerRelations.u12, IntegerRelations.u21, generator, equation, inverse, FreeGroup.invRev,
      eval, FreeGroup.lift_mk, mul_inv_rev, mul_assoc] using he
  · have he := hb 1
    dsimp only at he
    rw [unitaryDist_eq_length] at he
    simpa [integerBraidPair, IntegerRelations.relator, IntegerRelations.relators,
      IntegerRelations.u13, IntegerRelations.u31, generator, equation, inverse, FreeGroup.invRev,
      eval, FreeGroup.lift_mk, mul_inv_rev, mul_assoc] using he
  · have he := hb 2
    dsimp only at he
    rw [unitaryDist_eq_length] at he
    simpa [integerBraidPair, IntegerRelations.relator, IntegerRelations.relators,
      IntegerRelations.u23, IntegerRelations.u32, generator, equation, inverse, FreeGroup.invRev,
      eval, FreeGroup.lift_mk, mul_inv_rev, mul_assoc] using he

/-- All fifteen integer-family defects of the actual full dictionary are at most 27ε. -/
theorem integer_from_intermediate {n : ℕ} [NeZero n] (x a t z q : UnitaryMatrix n) {ε : ℝ}
    (hε : 0 ≤ ε) (ht : t^6 = 1) (hq : q*q = 1) (hqt : q*t*q = t⁻¹)
    (h : ∀ i : Fin 17, i.val ≠ 0 → unitaryLength (UnitaryReadout.intermediate x a t z q i) ≤ ε) :
    ∀ i : Fin 15, unitaryLength (eval (FullRelations.actionTuple (UnitaryReadout.full x a t z q))
      (IntegerRelations.relator i)) ≤ 27*ε :=
  all_integer_relations_of_nonbraid _ hε (integer_nonbraid_from_intermediate x a t z q ht hq hqt h)

end PolyCounterexample.Rigidity
