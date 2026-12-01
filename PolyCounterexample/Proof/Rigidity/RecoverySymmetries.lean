module

public import PolyCounterexample.Spec.RelationRecovery
public import PolyCounterexample.Proof.Rigidity.SymmetryRecovery
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Rigidity

variable {G : Type*} [Group G]

/-- The orbit of an element under conjugation by a three-cycle. -/
def threeOrbit (r a : G) : Fin 3 → G := ![a, r*a*r⁻¹, r⁻¹*a*r]

/-- For an element of order dividing three, its square equals its inverse. -/
theorem square_eq_inverse {r : G} (hr : r^3 = 1) : r*r = r⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [pow_succ, pow_zero, one_mul] using hr

/-- Conjugation cycles the indices of a three-orbit. -/
theorem threeOrbit_cycle {r : G} (hr : r^3 = 1) (a : G) (i : Fin 3) :
    r * threeOrbit r a i * r⁻¹ = threeOrbit r a (i+1) := by
  have hrr := square_eq_inverse hr
  have hii : r⁻¹*r⁻¹ = r := by rw [← mul_inv_rev, hrr, inv_inv]
  fin_cases i
  · rfl
  · change r*(r*a*r⁻¹)*r⁻¹ = r⁻¹*a*r
    calc
      _ = (r*r)*a*(r⁻¹*r⁻¹) := by group
      _ = _ := by rw [hrr, hii]
  · change r*(r⁻¹*a*r)*r⁻¹ = a
    group

/-- Dihedral reflection reverses the indices of a three-orbit. -/
theorem threeOrbit_reflection {r q : G} (hq : q*q = 1) (hqr : q*r*q = r⁻¹)
    (a : G) (i : Fin 3) :
    q * threeOrbit r a i * q = threeOrbit r (q*a*q) (-i) := by
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hqr' : q*r*q⁻¹ = r⁻¹ := by rw [hqi]; exact hqr
  have hqri : q*r⁻¹*q⁻¹ = r := by
    have h := congrArg Inv.inv hqr'
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using h
  fin_cases i
  · rfl
  · change q*(r*a*r⁻¹)*q = r⁻¹*(q*a*q)*r
    calc
      _ = q*(r*a*r⁻¹)*q⁻¹ := by rw [hqi]
      _ = (q*r*q⁻¹)*(q*a*q⁻¹)*(q*r⁻¹*q⁻¹) := by group
      _ = _ := by rw [hqr', hqri, hqi]
  · change q*(r⁻¹*a*r)*q = r*(q*a*q)*r⁻¹
    calc
      _ = q*(r⁻¹*a*r)*q⁻¹ := by rw [hqi]
      _ = (q*r⁻¹*q⁻¹)*(q*a*q⁻¹)*(q*r*q⁻¹) := by group
      _ = _ := by rw [hqri, hqr', hqi]

/-- Taking inverses commutes with forming a three-orbit. -/
theorem threeOrbit_inverse (r a : G) (i : Fin 3) :
    threeOrbit r a⁻¹ i = (threeOrbit r a i)⁻¹ := by
  fin_cases i <;> simp [threeOrbit, mul_inv_rev, mul_assoc]

/-- Reflection conjugation inverts every power of the rotated element. -/
theorem conjugation_power {q t : G} (hq : q*q = 1) (hqt : q*t*q = t⁻¹) (k : ℕ) :
    q*t^k*q = (t^k)⁻¹ := by
  have hqi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left hq).symm
  have hm : MulAut.conj q t = t⁻¹ := by change q*t*q⁻¹ = t⁻¹; rw [hqi]; exact hqt
  have he := map_pow (MulAut.conj q) t k
  change q*t^k*q⁻¹ = (MulAut.conj q t)^k at he
  rw [hm, hqi, inv_pow] at he
  exact he

/-- The unitary readout has the cyclic, reflection, and involution identities used downstream. -/
theorem readout_finite_orders {n : ℕ} (t q : ThomGame.Analysis.UnitaryMatrix n)
    (hq : q*q = 1) (hqt : q*t*q = t⁻¹) (ht : t^6 = 1) :
    (UnitaryReadout.r t)^3 = 1 ∧ (UnitaryReadout.v t)^2 = 1 ∧
      q*UnitaryReadout.r t*q = (UnitaryReadout.r t)⁻¹ ∧
      q*UnitaryReadout.v t*q = UnitaryReadout.v t ∧
      UnitaryReadout.ell t q * UnitaryReadout.ell t q = 1 := by
  have hr : (UnitaryReadout.r t)^3 = 1 := by simpa only [UnitaryReadout.r, ← pow_mul] using ht
  have hv : (UnitaryReadout.v t)^2 = 1 := by simpa only [UnitaryReadout.v, ← pow_mul] using ht
  have hqr := conjugation_power hq hqt 2
  have hqv := conjugation_power hq hqt 3
  have hvi : (UnitaryReadout.v t)⁻¹ = UnitaryReadout.v t := by
    apply (eq_inv_of_mul_eq_one_left _).symm
    simpa only [pow_two] using hv
  have hvq : q*UnitaryReadout.v t*q = UnitaryReadout.v t := by
    change q*t^3*q = _
    rw [hqv]
    exact hvi
  have he : UnitaryReadout.ell t q * UnitaryReadout.ell t q = 1 := by
    change (t^2*q)*(t^2*q) = 1
    calc
      _ = t^2*(q*t^2*q) := by group
      _ = 1 := by rw [hqr, mul_inv_cancel]
  exact ⟨hr, hv, hqr, hvq, he⟩

end PolyCounterexample.Rigidity
