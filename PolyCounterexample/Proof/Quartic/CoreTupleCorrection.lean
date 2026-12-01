module

public import PolyCounterexample.Proof.Quartic.CoreSeedCorrection
public import PolyCounterexample.Proof.Quartic.Rounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

/-- Evaluate a dictionary letter in a tuple of unitary matrices. -/
def unitaryLetter (U : Symbol → UnitaryMatrix d) (l : Letter) : UnitaryMatrix d :=
  if l.2 then (U l.1)⁻¹ else U l.1

/-- Evaluate a one- or two-letter dictionary word in a tuple of unitary matrices. -/
def unitaryShort (U : Symbol → UnitaryMatrix d) : ShortWord → UnitaryMatrix d
  | .one a => unitaryLetter U a
  | .two a b => unitaryLetter U a*unitaryLetter U b

theorem unitaryLetter_value (U : Symbol → UnitaryMatrix d) (l : Letter) :
    (unitaryLetter U l).val = dictionaryLetter (fun u => (U u).val) l := by
  unfold unitaryLetter dictionaryLetter
  split <;> rfl

theorem unitaryShort_value (U : Symbol → UnitaryMatrix d) (w : ShortWord) :
    (unitaryShort U w).val = dictionaryShort (fun u => (U u).val) w := by
  cases w with
  | one a => exact unitaryLetter_value U a
  | two a b =>
    change (unitaryLetter U a).val*(unitaryLetter U b).val = _
    rw [unitaryLetter_value,unitaryLetter_value]
    rfl

theorem unitaryShort_dist (U : Symbol → UnitaryMatrix d) (L R : ShortWord) :
    unitaryDist (unitaryShort U L) (unitaryShort U R) =
      hsNorm (dictionaryShort (fun u => (U u).val) L-dictionaryShort (fun u => (U u).val) R) := by
  rw [unitaryDist,unitaryShort_value,unitaryShort_value]

theorem dictionary_symmetry_square (U : Symbol → UnitaryMatrix d)
    (hself : ∀ u, 15 ≤ u.val → star (U u).val = (U u).val)
    (u : Symbol) (hu : 15 ≤ u.val) : U u*U u = 1 := by
  apply Subtype.ext
  have h := (U u).prop.1
  change star (U u).val*(U u).val = 1 at h
  rw [hself u hu] at h
  exact h

/-- The exact core seed is constructed from the literal 31 rounded
quadratic equations. No relation-recovery result is an input assumption. -/
theorem core_seed_of_quadratic_equations (U : Symbol → UnitaryMatrix d) {e : ℝ}
    (hself : ∀ u, 15 ≤ u.val → star (U u).val = (U u).val)
    (hres : ∀ LR ∈ quadraticEquations,
      hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
        dictionaryShort (fun u => (U u).val) LR.2) ≤ e) :
    ∃ t z s : UnitaryMatrix d,
      t^6 = 1 ∧ U D.q*t*U D.q = t⁻¹ ∧ U D.q*z*U D.q = z⁻¹ ∧
      s*s = 1 ∧ (U D.q*s)^3 = 1 ∧
      unitaryDist (U D.t) t ≤ 11*e ∧ unitaryDist (U D.z) z ≤ e ∧ unitaryDist (U D.s) s ≤ 2*e := by
  have hrel (L R : ShortWord) (hLR : (L,R) ∈ quadraticEquations) :
      unitaryDist (unitaryShort U L) (unitaryShort U R) ≤ e := by
    rw [unitaryShort_dist]
    exact hres (L,R) hLR
  have hQ := dictionary_symmetry_square U hself D.q (by decide)
  have hS := dictionary_symmetry_square U hself D.s (by decide)
  have hV := dictionary_symmetry_square U hself D.v (by decide)
  have hR : unitaryDist (U D.r) (U D.t*U D.t) ≤ e :=
    hrel (.one (plain D.r)) (.two (plain D.t) (plain D.t)) (by decide)
  have hTV : unitaryDist (U D.v) (U D.t*U D.r) ≤ e :=
    hrel (.one (plain D.v)) (.two (plain D.t) (plain D.r)) (by decide)
  have hTrev : unitaryDist (U D.q*U D.t) ((U D.t)⁻¹*U D.q) ≤ e :=
    hrel (.two (plain D.q) (plain D.t)) (.two (dagger D.t) (plain D.q)) (by decide)
  have hZrev : unitaryDist (U D.q*U D.z) ((U D.z)⁻¹*U D.q) ≤ e :=
    hrel (.two (plain D.q) (plain D.z)) (.two (dagger D.z) (plain D.q)) (by decide)
  have hJQ : unitaryDist (U D.j*U D.q) (U D.q*U D.s) ≤ e :=
    hrel (.two (plain D.j) (plain D.q)) (.two (plain D.q) (plain D.s)) (by decide)
  have hJS : unitaryDist (U D.j*U D.s) (U D.s*U D.q) ≤ e :=
    hrel (.two (plain D.j) (plain D.s)) (.two (plain D.s) (plain D.q)) (by decide)
  obtain ⟨t,ht6,htq,htdist⟩ := correct_core_time (U D.t) (U D.r) (U D.v) (U D.q) hQ hV hR hTV hTrev
  obtain ⟨z,hzq,hzdist⟩ := exists_reversal_correction (U D.z) (U D.q) hQ
  obtain ⟨s,hss,hs3,hsdist⟩ := correct_core_symmetry (U D.q) (U D.s) (U D.j) hQ hS hJQ hJS
  exact ⟨t,z,s,ht6,htq,hzq,hss,hs3,htdist,hzdist.trans hZrev,hsdist⟩

end PolyCounterexample.Quartic
