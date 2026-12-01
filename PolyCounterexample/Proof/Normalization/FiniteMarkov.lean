module

public import PolyCounterexample.Proof.Normalization.FiniteProbability
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteReversibleMarkov

open scoped BigOperators ComplexConjugate
variable {n : ℕ} {μ : FiniteProbability n} (P : FiniteReversibleMarkov μ)

theorem action_apply (f : Fin n → ℂ) (i : Fin n) : P.action f i = ∑ j, (P.kernel i j : ℂ) * f j := rfl

theorem stationary (j : Fin n) : ∑ i, μ.mass i * P.kernel i j = μ.mass j := by
  simp only [P.balance, ← Finset.mul_sum, P.row_sum, mul_one]

theorem preserves_one : P.action 1 = 1 := by
  ext i
  change (∑ j, (P.kernel i j : ℂ) * 1) = 1
  simp only [mul_one, ← Complex.ofReal_sum, P.row_sum, Complex.ofReal_one]

theorem preserves_integral (f : Fin n → ℂ) : μ.integral (P.action f) = μ.integral f := by
  unfold FiniteProbability.integral
  simp only [action_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum, P.stationary]

theorem action_norm_le_sum (f : Fin n → ℂ) (i : Fin n) :
    ‖P.action f i‖ ≤ ∑ j, P.kernel i j * ‖f j‖ := by
  rw [action_apply]
  calc
    _ ≤ ∑ j, ‖(P.kernel i j : ℂ) * f j‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg i j)]

theorem preserves_contractions (f : Fin n → ℂ) {c : ℝ} (hf : ∀ i, ‖f i‖ ≤ c) :
    ∀ i, ‖P.action f i‖ ≤ c := by
  intro i
  calc
    _ ≤ ∑ j, P.kernel i j * ‖f j‖ := P.action_norm_le_sum f i
    _ ≤ ∑ j, P.kernel i j * c := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf j) (P.nonneg i j))
    _ = c := by rw [← Finset.sum_mul, P.row_sum, one_mul]

theorem action_norm_sq_le (f : Fin n → ℂ) (i : Fin n) :
    ‖P.action f i‖^2 ≤ ∑ j, P.kernel i j * ‖f j‖^2 := by
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun j => P.kernel i j * ‖f j‖) (f := fun j => P.kernel i j)
    (g := fun j => P.kernel i j * ‖f j‖^2)
    (fun j _ => P.nonneg i j) (fun j _ => mul_nonneg (P.nonneg i j) (sq_nonneg _))
    (fun j _ => by nlinarith)
  rw [P.row_sum, one_mul] at hc
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun j _ => mul_nonneg (P.nonneg i j) (norm_nonneg _))).mpr
    (P.action_norm_le_sum f i)).trans hc

theorem weighted_normSq_contract (f : Fin n → ℂ) : μ.normSq (P.action f) ≤ μ.normSq f := by
  calc
    _ ≤ ∑ i, μ.mass i * ∑ j, P.kernel i j * ‖f j‖^2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (P.action_norm_sq_le f i) (μ.mass_pos i).le)
    _ = μ.normSq f := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, P.stationary]

theorem weighted_norm_contract (f : Fin n → ℂ) : μ.norm (P.action f) ≤ μ.norm f :=
  Real.sqrt_le_sqrt (P.weighted_normSq_contract f)

theorem edgeWeight_nonneg (i j : Fin n) : 0 ≤ P.edgeWeight i j := mul_nonneg (μ.mass_pos i).le (P.nonneg i j)

theorem edgeWeight_symm (i j : Fin n) : P.edgeWeight i j = P.edgeWeight j i := P.balance i j

theorem edgeWeight_row (i : Fin n) : ∑ j, P.edgeWeight i j = μ.mass i := by
  simp only [edgeWeight, ← Finset.mul_sum, P.row_sum, mul_one]

theorem edgeWeight_col (j : Fin n) : ∑ i, P.edgeWeight i j = μ.mass j := P.stationary j

theorem boundary_nonneg (S : Finset (Fin n)) : 0 ≤ P.boundary S :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => P.edgeWeight_nonneg i j))

theorem boundary_le_mass (S : Finset (Fin n)) : P.boundary S ≤ μ.setMass S := by
  apply Finset.sum_le_sum
  intro i _
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun j _ _ => P.edgeWeight_nonneg i j)).trans_eq (P.edgeWeight_row i)

theorem energy_nonneg (f : Fin n → ℂ) : 0 ≤ P.energy f :=
  div_nonneg (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
    (fun j _ => mul_nonneg (P.edgeWeight_nonneg i j) (sq_nonneg _)))) (by norm_num)

theorem pairing_action (f g : Fin n → ℂ) :
    μ.pairing f (P.action g) = ∑ i, ∑ j, (P.edgeWeight i j : ℂ) * conj (f i) * g j := by
  unfold FiniteProbability.pairing
  simp only [action_apply, Finset.mul_sum, edgeWeight, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem self_adjoint (f g : Fin n → ℂ) : μ.pairing (P.action f) g = μ.pairing f (P.action g) := by
  rw [P.pairing_action]
  unfold FiniteProbability.pairing
  simp only [action_apply, map_sum, map_mul, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hb : (μ.mass j : ℂ) * (P.kernel j i : ℂ) = (P.edgeWeight i j : ℂ) := by
    rw [← Complex.ofReal_mul, ← P.balance, edgeWeight]
  calc
    _ = ((μ.mass j : ℂ) * (P.kernel j i : ℂ)) * conj (f i) * g j := by ring
    _ = _ := by rw [hb]

/-- Express the Dirichlet energy as the difference between mass and self-pairing. -/
theorem energy_identity (f : Fin n → ℂ) : P.energy f = μ.normSq f - (μ.pairing f (P.action f)).re := by
  have hi (i j : Fin n) : ‖f i - f j‖^2 = ‖f i‖^2 + ‖f j‖^2 - 2 * (conj (f i) * f j).re := by
    have h := norm_sub_sq (𝕜 := ℂ) (f i) (f j)
    rw [RCLike.inner_apply] at h
    change ‖f i - f j‖^2 = ‖f i‖^2 - 2 * (f j * conj (f i)).re + ‖f j‖^2 at h
    simpa only [mul_comm (f j) (conj (f i))] using (by linarith :
      ‖f i - f j‖^2 = ‖f i‖^2 + ‖f j‖^2 - 2 * (f j * conj (f i)).re)
  have hleft : (∑ i, ∑ j, P.edgeWeight i j * ‖f i‖^2) = μ.normSq f := by
    simp only [← Finset.sum_mul, P.edgeWeight_row, FiniteProbability.normSq]
  have hright : (∑ i, ∑ j, P.edgeWeight i j * ‖f j‖^2) = μ.normSq f := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, P.edgeWeight_col, FiniteProbability.normSq]
  have hcross : (∑ i, ∑ j, P.edgeWeight i j * (conj (f i) * f j).re) =
      (μ.pairing f (P.action f)).re := by
    rw [P.pairing_action]
    simp only [Complex.re_sum, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold energy
  simp_rw [hi]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hleft, hright]
  simp_rw [mul_left_comm (P.edgeWeight _ _) 2]
  simp only [← Finset.mul_sum, hcross]
  ring

end PolyCounterexample.FiniteReversibleMarkov
