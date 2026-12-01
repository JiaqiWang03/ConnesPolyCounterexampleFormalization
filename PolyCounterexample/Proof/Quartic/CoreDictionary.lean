module

public import PolyCounterexample.Proof.Quartic.CoreTupleCorrection
public import PolyCounterexample.Spec.RelationRecovery
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

theorem unitaryDist_inverse (A B : UnitaryMatrix d) :
    unitaryDist A⁻¹ B⁻¹ = unitaryDist A B := by
  change hsNorm (star A.val-star B.val) = _
  rw [← star_sub]
  exact hsNorm_conjTranspose _

theorem unitaryDist_mul_three (A B C A' B' C' : UnitaryMatrix d) :
    unitaryDist (A*B*C) (A'*B'*C') ≤
      unitaryDist A A'+unitaryDist B B'+unitaryDist C C' := by
  have h := unitaryDist_mul_pair (A*B) C (A'*B') C'
  have h' := unitaryDist_mul_pair A B A' B'
  linarith

theorem unitaryDist_conjugation (A B A' B' : UnitaryMatrix d) :
    unitaryDist (A*B*A⁻¹) (A'*B'*A'⁻¹) ≤ 2*unitaryDist A A'+unitaryDist B B' := by
  have h := unitaryDist_mul_three A B A⁻¹ A' B' A'⁻¹
  rw [unitaryDist_inverse] at h
  linarith

theorem unitaryDist_commutators (A B A' B' : UnitaryMatrix d) :
    unitaryDist (unitaryGroupCommutator A B) (unitaryGroupCommutator A' B') ≤
      2*unitaryDist A A'+2*unitaryDist B B' := by
  have h := unitaryDist_mul_pair (A*B*A⁻¹) B⁻¹ (A'*B'*A'⁻¹) B'⁻¹
  have h' := unitaryDist_conjugation A B A' B'
  rw [unitaryDist_inverse] at h
  change unitaryDist (A*B*A⁻¹*B⁻¹) (A'*B'*A'⁻¹*B'⁻¹) ≤ _
  linarith

theorem unitaryDist_right_solve (A B C : UnitaryMatrix d) :
    unitaryDist A (B*C⁻¹) = unitaryDist (A*C) B := by
  simpa only [mul_assoc,inv_mul_cancel,mul_one] using
    (unitaryDist_mul_right A (B*C⁻¹) C).symm

theorem unitaryDist_left_solve (A B C : UnitaryMatrix d) :
    unitaryDist A (C⁻¹*B) = unitaryDist (C*A) B := by
  simpa only [← mul_assoc,mul_inv_cancel,one_mul] using
    (unitaryDist_mul_left C A (C⁻¹*B)).symm

theorem quadratic_commutator_readout (A B C P : UnitaryMatrix d) {e : ℝ}
    (hC : unitaryDist C (A*B) ≤ e)
    (hP : unitaryDist (C*A⁻¹) (P*B) ≤ e) :
    unitaryDist P (unitaryGroupCommutator A B) ≤ 2*e := by
  have h1 : unitaryDist P (C*A⁻¹*B⁻¹) ≤ e := by
    rw [unitaryDist_right_solve,unitaryDist_comm]
    exact hP
  have h2 : unitaryDist (C*A⁻¹*B⁻¹) (unitaryGroupCommutator A B) ≤ e := by
    simpa only [unitaryGroupCommutator,unitaryDist_mul_right] using hC
  have h := unitaryDist_triangle P (C*A⁻¹*B⁻¹) (unitaryGroupCommutator A B)
  linarith

/-- The twelve entries of the comparison table in the proof of A.6. -/
structure CoreComparison (U : Symbol → UnitaryMatrix d) (t z s : UnitaryMatrix d) (e : ℝ) : Prop where
  b : unitaryDist (U D.b) (UnitaryReadout.b (U D.a) (U D.q)) ≤ e
  r : unitaryDist (U D.r) (UnitaryReadout.r t) ≤ 23*e
  v : unitaryDist (U D.v) (UnitaryReadout.v t) ≤ 35*e
  z2 : unitaryDist (U D.z2) (UnitaryReadout.z2 t z) ≤ 48*e
  z3 : unitaryDist (U D.z3) (UnitaryReadout.z3 t z) ≤ 48*e
  aPlus : unitaryDist (U D.aPlus) (UnitaryReadout.aPlus (U D.a) t) ≤ 47*e
  d : unitaryDist (U D.d) (UnitaryReadout.d (s*z*s) z) ≤ 16*e
  ell : unitaryDist (U D.ell) (UnitaryReadout.ell t (U D.q)) ≤ 24*e
  e2 : unitaryDist (U D.e2) (UnitaryReadout.eTemporary (s*z*s) t z (U D.q)) ≤ 65*e
  p : unitaryDist (U D.p) (UnitaryReadout.p (s*z*s) t z (U D.q)) ≤ 164*e
  W : unitaryDist (U D.W) (U D.a*t^3*(U D.a)⁻¹) ≤ 36*e
  x : unitaryDist (U D.x) (s*z*s) ≤ 6*e

/-- Derive all twelve core comparison bounds directly from the rounded quadratic relations. -/
theorem core_dictionary_comparison (U : Symbol → UnitaryMatrix d) (t z s : UnitaryMatrix d)
    {e : ℝ} (hself : ∀ u, 15 ≤ u.val → star (U u).val = (U u).val)
    (hres : ∀ LR ∈ quadraticEquations,
      hsNorm (dictionaryShort (fun u => (U u).val) LR.1-
        dictionaryShort (fun u => (U u).val) LR.2) ≤ e)
    (ht : unitaryDist (U D.t) t ≤ 11*e) (hz : unitaryDist (U D.z) z ≤ e)
    (hs : unitaryDist (U D.s) s ≤ 2*e) : CoreComparison U t z s e := by
  have hrel (L R : ShortWord) (hLR : (L,R) ∈ quadraticEquations) :
      unitaryDist (unitaryShort U L) (unitaryShort U R) ≤ e := by
    rw [unitaryShort_dist]
    exact hres (L,R) hLR
  have hqi : (U D.q)⁻¹ = U D.q :=
    (eq_inv_of_mul_eq_one_left (dictionary_symmetry_square U hself D.q (by decide))).symm
  have hsi : (U D.s)⁻¹ = U D.s :=
    (eq_inv_of_mul_eq_one_left (dictionary_symmetry_square U hself D.s (by decide))).symm
  have heli : (U D.ell)⁻¹ = U D.ell :=
    (eq_inv_of_mul_eq_one_left (dictionary_symmetry_square U hself D.ell (by decide))).symm
  have hb : unitaryDist (U D.b) (UnitaryReadout.b (U D.a) (U D.q)) ≤ e := by
    have h := hrel (.two (plain D.b) (plain D.q)) (.two (plain D.q) (plain D.a)) (by decide)
    change unitaryDist (U D.b*U D.q) (U D.q*U D.a) ≤ e at h
    rw [← unitaryDist_right_solve,hqi] at h
    exact h
  have hr : unitaryDist (U D.r) (UnitaryReadout.r t) ≤ 23*e := by
    have h1 := hrel (.one (plain D.r)) (.two (plain D.t) (plain D.t)) (by decide)
    change unitaryDist (U D.r) (U D.t*U D.t) ≤ e at h1
    have h2 := unitaryDist_mul_pair (U D.t) (U D.t) t t
    have h3 := unitaryDist_triangle (U D.r) (U D.t*U D.t) (t*t)
    change unitaryDist (U D.r) (t^2) ≤ _
    rw [pow_two]
    linarith
  have hv : unitaryDist (U D.v) (UnitaryReadout.v t) ≤ 35*e := by
    have h1 := hrel (.one (plain D.v)) (.two (plain D.t) (plain D.r)) (by decide)
    change unitaryDist (U D.v) (U D.t*U D.r) ≤ e at h1
    have h2 := unitaryDist_mul_pair (U D.t) (U D.r) t (UnitaryReadout.r t)
    have h3 := unitaryDist_triangle (U D.v) (U D.t*U D.r) (t*UnitaryReadout.r t)
    have he : t*UnitaryReadout.r t = UnitaryReadout.v t := by
      simp only [UnitaryReadout.r,UnitaryReadout.v,pow_succ,pow_zero,mul_one,one_mul,mul_assoc]
    rw [he] at h2 h3
    linarith
  have hconj (u w : Symbol) (C : UnitaryMatrix d) {k : ℝ}
      (hw : unitaryDist (U w) C ≤ k*e)
      (h : unitaryDist (U u*U D.r) (U D.r*U w) ≤ e) :
      unitaryDist (U u) (UnitaryReadout.r t*C*(UnitaryReadout.r t)⁻¹) ≤ (1+46+k)*e := by
    rw [← unitaryDist_right_solve] at h
    have h2 := unitaryDist_conjugation (U D.r) (U w) (UnitaryReadout.r t) C
    have h3 := unitaryDist_triangle (U u) (U D.r*U w*(U D.r)⁻¹)
      (UnitaryReadout.r t*C*(UnitaryReadout.r t)⁻¹)
    nlinarith
  have hz2 : unitaryDist (U D.z2) (UnitaryReadout.z2 t z) ≤ 48*e := by
    have h := hconj D.z2 D.z z (k := 1) (by simpa using hz)
      (hrel (.two (plain D.z2) (plain D.r)) (.two (plain D.r) (plain D.z)) (by decide))
    norm_num at h
    exact h
  have haPlus : unitaryDist (U D.aPlus) (UnitaryReadout.aPlus (U D.a) t) ≤ 47*e := by
    have h := hconj D.aPlus D.a (U D.a) (k := 0) (by simp)
      (hrel (.two (plain D.aPlus) (plain D.r)) (.two (plain D.r) (plain D.a)) (by decide))
    norm_num at h
    exact h
  have hz3 : unitaryDist (U D.z3) (UnitaryReadout.z3 t z) ≤ 48*e := by
    have h1 := hrel (.two (plain D.r) (plain D.z3)) (.two (plain D.z) (plain D.r)) (by decide)
    change unitaryDist (U D.r*U D.z3) (U D.z*U D.r) ≤ e at h1
    rw [← unitaryDist_left_solve,← mul_assoc] at h1
    have h2 := unitaryDist_conjugation (U D.r)⁻¹ (U D.z) (UnitaryReadout.r t)⁻¹ z
    simp only [inv_inv,unitaryDist_inverse] at h2
    have h3 := unitaryDist_triangle (U D.z3) ((U D.r)⁻¹*U D.z*U D.r) (UnitaryReadout.z3 t z)
    change unitaryDist (U D.z3) ((UnitaryReadout.r t)⁻¹*z*UnitaryReadout.r t) ≤ _
    dsimp only [UnitaryReadout.z3] at h3
    linarith
  have hx : unitaryDist (U D.x) (s*z*s) ≤ 6*e := by
    have h1 := hrel (.two (plain D.x) (plain D.s)) (.two (plain D.s) (plain D.z)) (by decide)
    change unitaryDist (U D.x*U D.s) (U D.s*U D.z) ≤ e at h1
    rw [← unitaryDist_right_solve,hsi] at h1
    have h2 := unitaryDist_mul_three (U D.s) (U D.z) (U D.s) s z s
    have h3 := unitaryDist_triangle (U D.x) (U D.s*U D.z*U D.s) (s*z*s)
    linarith
  have hd : unitaryDist (U D.d) (UnitaryReadout.d (s*z*s) z) ≤ 16*e := by
    have h1 := quadratic_commutator_readout (U D.x) (U D.z) (U D.Cd) (U D.d)
      (hrel (.one (plain D.Cd)) (.two (plain D.x) (plain D.z)) (by decide))
      (hrel (.two (plain D.Cd) (dagger D.x)) (.two (plain D.d) (plain D.z)) (by decide))
    have h2 := unitaryDist_commutators (U D.x) (U D.z) (s*z*s) z
    have h3 := unitaryDist_triangle (U D.d) (unitaryGroupCommutator (U D.x) (U D.z))
      (unitaryGroupCommutator (s*z*s) z)
    change unitaryDist (U D.d) (unitaryGroupCommutator (s*z*s) z) ≤ _
    linarith
  have hell : unitaryDist (U D.ell) (UnitaryReadout.ell t (U D.q)) ≤ 24*e := by
    have h1 := hrel (.one (plain D.ell)) (.two (plain D.r) (plain D.q)) (by decide)
    change unitaryDist (U D.ell) (U D.r*U D.q) ≤ e at h1
    have h2 := unitaryDist_triangle (U D.ell) (U D.r*U D.q) (UnitaryReadout.r t*U D.q)
    rw [unitaryDist_mul_right] at h2
    exact h2.trans (by linarith)
  have he2 : unitaryDist (U D.e2) (UnitaryReadout.eTemporary (s*z*s) t z (U D.q)) ≤ 65*e := by
    have h1 := hrel (.two (plain D.e2) (plain D.ell)) (.two (plain D.ell) (dagger D.d)) (by decide)
    change unitaryDist (U D.e2*U D.ell) (U D.ell*(U D.d)⁻¹) ≤ e at h1
    rw [← unitaryDist_right_solve,heli] at h1
    have h2 := unitaryDist_mul_three (U D.ell) (U D.d)⁻¹ (U D.ell)
      (UnitaryReadout.ell t (U D.q)) (UnitaryReadout.d (s*z*s) z)⁻¹ (UnitaryReadout.ell t (U D.q))
    rw [unitaryDist_inverse] at h2
    have h3 := unitaryDist_triangle (U D.e2) (U D.ell*(U D.d)⁻¹*U D.ell)
      (UnitaryReadout.eTemporary (s*z*s) t z (U D.q))
    exact h3.trans (by dsimp only [UnitaryReadout.eTemporary]; linarith)
  have hp : unitaryDist (U D.p) (UnitaryReadout.p (s*z*s) t z (U D.q)) ≤ 164*e := by
    have h1 := quadratic_commutator_readout (U D.d)⁻¹ (U D.e2) (U D.Cp) (U D.p)
      (hrel (.one (plain D.Cp)) (.two (dagger D.d) (plain D.e2)) (by decide))
      (by
        rw [inv_inv]
        exact hrel (.two (plain D.Cp) (plain D.d)) (.two (plain D.p) (plain D.e2)) (by decide))
    have h2 := unitaryDist_commutators (U D.d)⁻¹ (U D.e2)
      (UnitaryReadout.d (s*z*s) z)⁻¹ (UnitaryReadout.eTemporary (s*z*s) t z (U D.q))
    rw [unitaryDist_inverse] at h2
    have h3 := unitaryDist_triangle (U D.p) (unitaryGroupCommutator (U D.d)⁻¹ (U D.e2))
      (unitaryGroupCommutator (UnitaryReadout.d (s*z*s) z)⁻¹ (UnitaryReadout.eTemporary (s*z*s) t z (U D.q)))
    have he : unitaryGroupCommutator (UnitaryReadout.d (s*z*s) z)⁻¹
        (UnitaryReadout.eTemporary (s*z*s) t z (U D.q)) = UnitaryReadout.p (s*z*s) t z (U D.q) := by
      simp only [unitaryGroupCommutator,inv_inv,UnitaryReadout.p]
    rw [he] at h2 h3
    linarith
  have hW : unitaryDist (U D.W) (U D.a*t^3*(U D.a)⁻¹) ≤ 36*e := by
    have h1 := hrel (.two (plain D.W) (plain D.a)) (.two (plain D.a) (plain D.v)) (by decide)
    change unitaryDist (U D.W*U D.a) (U D.a*U D.v) ≤ e at h1
    rw [← unitaryDist_right_solve] at h1
    have h2 := unitaryDist_triangle (U D.W) (U D.a*U D.v*(U D.a)⁻¹) (U D.a*t^3*(U D.a)⁻¹)
    rw [unitaryDist_mul_right,unitaryDist_mul_left] at h2
    change unitaryDist (U D.v) (t^3) ≤ 35*e at hv
    exact h2.trans (by linarith)
  exact ⟨hb,hr,hv,hz2,hz3,haPlus,hd,hell,he2,hp,hW,hx⟩

end PolyCounterexample.Quartic
