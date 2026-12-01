module

public import PolyCounterexample.Spec.IntegerCoefficients
public import PolyCounterexample.Proof.Algebra.MultiStarScalar
public import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

variable {n : ℕ} {p q : MultiPolynomial n ℚ}

/-- Rationalization commutes with the polynomial star operation. -/
theorem rationalizePolynomial_star (p : MultiPolynomial n ℤ) :
    rationalizePolynomial (star p) = star (rationalizePolynomial p) := by
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [star_add,map_add,hp,hq]
  | single w c =>
    change rationalizePolynomial (multiAdjoint (MonoidAlgebra.single w c)) =
      multiAdjoint (rationalizePolynomial (MonoidAlgebra.single w c))
    simp only [multiAdjoint_single,rationalizePolynomial,MonoidAlgebra.mapRingHom_single,
      star_trivial]

/-- The zero polynomial has integer coefficients. -/
theorem HasIntegerCoefficients.zero : HasIntegerCoefficients (0 : MultiPolynomial n ℚ) := ⟨0,map_zero _⟩

/-- The unit polynomial has integer coefficients. -/
theorem HasIntegerCoefficients.one : HasIntegerCoefficients (1 : MultiPolynomial n ℚ) := ⟨1,map_one _⟩

/-- Every embedded integer has integer coefficients. -/
theorem HasIntegerCoefficients.intCast (m : ℤ) : HasIntegerCoefficients (m : MultiPolynomial n ℚ) := ⟨m,map_intCast _ _⟩

/-- Every polynomial variable has integer coefficients. -/
theorem HasIntegerCoefficients.variable (j : Fin n) : HasIntegerCoefficients (multiVariable (R := ℚ) j) := by
  refine ⟨multiVariable j,?_⟩
  simp only [multiVariable,rationalizePolynomial,MonoidAlgebra.mapRingHom_single,map_one]

/-- Sums of polynomials with integer coefficients have integer coefficients. -/
theorem HasIntegerCoefficients.add (hp : HasIntegerCoefficients p) (hq : HasIntegerCoefficients q) :
    HasIntegerCoefficients (p+q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a+b,map_add _ _ _⟩

/-- Differences of polynomials with integer coefficients have integer coefficients. -/
theorem HasIntegerCoefficients.sub (hp : HasIntegerCoefficients p) (hq : HasIntegerCoefficients q) :
    HasIntegerCoefficients (p-q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a-b,map_sub _ _ _⟩

/-- Products of polynomials with integer coefficients have integer coefficients. -/
theorem HasIntegerCoefficients.mul (hp : HasIntegerCoefficients p) (hq : HasIntegerCoefficients q) :
    HasIntegerCoefficients (p*q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a*b,map_mul _ _ _⟩

/-- Powers of polynomials with integer coefficients have integer coefficients. -/
theorem HasIntegerCoefficients.pow (hp : HasIntegerCoefficients p) (k : ℕ) :
    HasIntegerCoefficients (p^k) := by
  obtain ⟨a,rfl⟩ := hp
  exact ⟨a^k,map_pow _ _ _⟩

/-- The star preserves the integer-coefficient property. -/
theorem HasIntegerCoefficients.star (hp : HasIntegerCoefficients p) : HasIntegerCoefficients (Star.star p) := by
  obtain ⟨a,rfl⟩ := hp
  exact ⟨Star.star a,rationalizePolynomial_star a⟩

/-- Integer scalar multiplication preserves integer coefficients. -/
theorem HasIntegerCoefficients.zsmul (hp : HasIntegerCoefficients p) (m : ℤ) : HasIntegerCoefficients (m • p) := by
  obtain ⟨a,rfl⟩ := hp
  exact ⟨m • a,map_zsmul _ _ _⟩

/-- Integer scalar multiplication preserves integer coefficients. -/
theorem HasIntegerCoefficients.int_smul (hp : HasIntegerCoefficients p) (m : ℤ) :
    HasIntegerCoefficients ((m:ℚ) • p) := by
  rw [Int.cast_smul_eq_zsmul]
  exact hp.zsmul m

/-- Natural scalar multiplication preserves integer coefficients. -/
theorem HasIntegerCoefficients.nat_smul (hp : HasIntegerCoefficients p) (m : ℕ) :
    HasIntegerCoefficients ((m:ℚ) • p) := by
  simpa only [Int.cast_natCast] using hp.int_smul (m:ℤ)

/-- Finite sums of polynomials with integer coefficients have integer coefficients. -/
theorem HasIntegerCoefficients.finsetSum {ι : Type*} (s : Finset ι) (ps : ι → MultiPolynomial n ℚ)
    (h : ∀ i ∈ s, HasIntegerCoefficients (ps i)) : HasIntegerCoefficients (∑ i ∈ s, ps i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasIntegerCoefficients.zero : HasIntegerCoefficients (0 : MultiPolynomial n ℚ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end PolyCounterexample
