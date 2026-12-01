module

public import PolyCounterexample.Proof.Spectral.FiniteFilteringPowers
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open scoped BigOperators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

/-- Finite-dimensional spectral data, with both diagonalization identities
included explicitly. It is constructed below from the proved spectral theorem. -/
structure FiniteSpectralResolution (T : H →L[ℂ] H) (ι : Type*) [Fintype ι] where
  basis : OrthonormalBasis ι ℂ H
  value : ι → ℝ
  basis_eigenvector : ∀ i, T (basis i) = (value i : ℂ) • basis i
  coordinate : ∀ x i, basis.repr (T x) i = (value i : ℂ) * basis.repr x i

/-- Construct finite spectral data from the finite-dimensional spectral theorem. -/
def finiteSpectralResolution [FiniteDimensional ℂ H] (T : H →L[ℂ] H) (hT : T.IsSymmetric) :
    FiniteSpectralResolution T (Fin (Module.finrank ℂ H)) where
  basis := hT.eigenvectorBasis rfl
  value := hT.eigenvalues rfl
  basis_eigenvector := hT.apply_eigenvectorBasis rfl
  coordinate := hT.eigenvectorBasis_apply_self_apply rfl

namespace FiniteSpectralResolution

variable {T : H →L[ℂ] H} (D : FiniteSpectralResolution T ι)

/-- The squared spectral weight of a vector in one coordinate. -/
def weight (x : H) (i : ι) : ℝ := ‖D.basis.repr x i‖^2

theorem weight_nonneg (x : H) (i : ι) : 0 ≤ D.weight x i := sq_nonneg _

theorem weight_sum (x : H) : (∑ i, D.weight x i) = ‖x‖^2 := by
  simpa only [weight, OrthonormalBasis.repr_apply_apply] using D.basis.sum_sq_norm_inner_right x

theorem weight_mass_le (x : H) (hx : ‖x‖ ≤ 1) : (∑ i, D.weight x i) ≤ 1 := by
  rw [D.weight_sum]
  nlinarith [norm_nonneg x]

theorem value_nonneg (hT : 0 ≤ T) (i : ι) : 0 ≤ D.value i := by
  have he := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_right (D.basis i)
  rw [D.basis_eigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
    OrthonormalBasis.norm_eq_one] at he
  simpa using he

theorem value_le_one (hT : T ≤ 1) (i : ι) : D.value i ≤ 1 := by
  have he := (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT)).re_inner_nonneg_right
    (D.basis i)
  rw [sub_apply, one_apply_eq_self, D.basis_eigenvector, inner_sub_right, inner_smul_right,
    inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one] at he
  simpa using he

theorem value_range (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (i : ι) : 0 ≤ D.value i ∧ D.value i ≤ 1 :=
  ⟨D.value_nonneg hT0 i, D.value_le_one hT1 i⟩

theorem scalar_pairing (z : ℂ) (a : ℝ) : (inner ℂ z ((a : ℂ) * z)).re = a * ‖z‖^2 := by
  simp only [RCLike.inner_apply]
  change (((a : ℂ) * z) * star z).re = _
  rw [mul_assoc]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

theorem quadratic_diagonal (x y : H) (a : ι → ℝ)
    (hy : ∀ i, D.basis.repr y i = (a i : ℂ) * D.basis.repr x i) :
    (inner ℂ x y).re = ∑ i, D.weight x i * a i := by
  rw [← D.basis.repr.inner_map_map x y, PiLp.inner_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hy, scalar_pairing]
  exact mul_comm _ _

theorem norm_sq_diagonal (x y : H) (a : ι → ℝ)
    (hy : ∀ i, D.basis.repr y i = (a i : ℂ) * D.basis.repr x i) :
    ‖y‖^2 = ∑ i, D.weight x i * (a i)^2 := by
  rw [← D.weight_sum y]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight, hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

theorem energy_formula (x : H) : (inner ℂ x (T x)).re = Filtering.energy (D.weight x) D.value :=
  D.quadratic_diagonal x (T x) D.value (D.coordinate x)

theorem filter_coordinate (n : ℕ) (x : H) (i : ι) :
    D.basis.repr ((((1 : H →L[ℂ] H) - T)^n) x) i =
      ((1 - D.value i)^n : ℝ) * D.basis.repr x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simp only [sub_apply, one_apply_eq_self, map_sub, PiLp.sub_apply, D.coordinate, ih]
    push_cast
    ring

theorem filter_weight (n : ℕ) (x : H) (i : ι) :
    D.weight ((((1 : H →L[ℂ] H) - T)^n) x) i = D.weight x i * (1 - D.value i)^(2 * n) := by
  simp only [weight, D.filter_coordinate, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [← pow_mul, Nat.mul_comm n 2, mul_comm]

theorem filtered_energy_formula (n : ℕ) (x : H) :
    (inner ℂ ((((1 : H →L[ℂ] H) - T)^n) x) (T ((((1 : H →L[ℂ] H) - T)^n) x))).re =
      Filtering.filteredEnergy (D.weight x) D.value n := by
  rw [D.energy_formula]
  unfold Filtering.energy Filtering.filteredEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [D.filter_weight]
  ring

theorem displacement_formula (n : ℕ) (x : H) :
    ‖x - (((1 : H →L[ℂ] H) - T)^n) x‖^2 = Filtering.displacementSq (D.weight x) D.value n := by
  apply D.norm_sq_diagonal x _ (fun i => 1 - (1 - D.value i)^n)
  intro i
  simp only [map_sub, PiLp.sub_apply, D.filter_coordinate]
  push_cast
  ring

theorem power_difference_formula (j k : ℕ) (x : H) :
    ‖(((1 : H →L[ℂ] H) - T)^j) x - (((1 : H →L[ℂ] H) - T)^k) x‖^2 =
      Filtering.powerDifferenceSq (D.weight x) D.value j k := by
  apply D.norm_sq_diagonal x _ (fun i => (1 - D.value i)^j - (1 - D.value i)^k)
  intro i
  simp only [map_sub, PiLp.sub_apply, D.filter_coordinate]
  push_cast
  ring

theorem polynomial_formula (lam : ℝ) (x : H) :
    (inner ℂ x ((T * T - lam • T) x)).re =
      ∑ i, D.weight x i * ((D.value i)^2 - lam * D.value i) := by
  apply D.quadratic_diagonal x _ (fun i => (D.value i)^2 - lam * D.value i)
  intro i
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, map_sub, PiLp.sub_apply,
    ← Complex.coe_smul, map_smul, PiLp.smul_apply, D.coordinate]
  push_cast
  ring

theorem filtered_polynomial_formula (lam : ℝ) (n : ℕ) (x : H) :
    (inner ℂ ((((1 : H →L[ℂ] H) - T)^n) x)
      ((T * T - lam • T) ((((1 : H →L[ℂ] H) - T)^n) x))).re =
      ∑ i, D.weight x i * ((D.value i)^2 - lam * D.value i) * (1 - D.value i)^(2 * n) := by
  rw [D.polynomial_formula]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.filter_weight]
  ring

end FiniteSpectralResolution

end PolyCounterexample.Spectral
