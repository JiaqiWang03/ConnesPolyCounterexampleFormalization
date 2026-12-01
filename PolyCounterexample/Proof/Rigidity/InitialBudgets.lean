module

public import PolyCounterexample.Spec.RigidityParameters
public import PolyCounterexample.Proof.Spectral.FilteringParameters
public import PolyCounterexample.Proof.Normalization.Parameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.RigidityParameters

open FilteringParameters Spectral.Filtering

/-- The algebraic tolerance `zetaAlg` is positive. -/
theorem zetaAlg_pos : 0 < zetaAlg := by unfold zetaAlg; positivity

/-- The algebraic tolerance `zetaAlg` is less than one. -/
theorem zetaAlg_lt_one : zetaAlg < 1 := by
  apply (inv_lt_one₀ (by positivity)).mpr
  exact one_lt_pow₀ (by norm_num) (by omega)

/-- Express the spectral parameter `thetaSp` as an explicit dyadic constant. -/
theorem thetaSp_eq : thetaSp = ((2 : ℝ)^13696)⁻¹ := by
  unfold thetaSp CommutantParameters.theta zetaAlg
  simp only [← inv_pow, ← pow_mul, div_eq_mul_inv, ← pow_add]

/-- The spectral parameter `thetaSp` is positive. -/
theorem thetaSp_pos : 0 < thetaSp := by rw [thetaSp_eq]; positivity

/-- The spectral parameter `thetaSp` is less than one. -/
theorem thetaSp_lt_one : thetaSp < 1 := by
  rw [thetaSp_eq]
  apply (inv_lt_one₀ (by positivity)).mpr
  exact one_lt_pow₀ (by norm_num) (by omega)

/-- The spectral dyadic cutoff has the explicit bound 13700. -/
theorem dyadic_cutoff_bound : dyadicCeil (16 / thetaSp) ≤ 13700 := by
  apply (dyadicCeil_le_iff _ _).mpr
  rw [thetaSp_eq, div_eq_mul_inv, inv_inv]
  have he : (16 : ℝ) = 2^4 := by norm_num
  rw [he, ← pow_add]

/-- The dimension-free small constants in the first table of Lemma 5.1. -/
theorem initial_input_bounds {m : ℕ} {lam C : ℝ} (h : PaperInput m lam C) :
    0 < m ∧ m ≤ 2^14 ∧ (2^9 : ℝ)⁻¹ ≤ kappa lam ∧ kappa lam ≤ 1/4 ∧
      C ≤ 2^80 ∧ (2^46 : ℝ)⁻¹ ≤ c lam ∧
      (2^19 : ℝ)⁻¹ ≤ kappaPrime lam ∧ C0 lam ≤ 2^38 ∧
      K0 m lam ≤ 2^42 ∧ Kb m lam ≤ 2^50 ∧ Kgamma m lam ≤ 2^82 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    norm_num [kappa, c, kappaPrime, C0, K0, Kb, Kgamma]

/-- The filtering dimension parameter `N` is at most `2^60`. -/
theorem filtering_N_bound {m : ℕ} {lam C : ℝ} (h : PaperInput m lam C) :
    N lam thetaSp ≤ 2^60 := by
  have hceil : ⌈1 / c lam⌉₊ ≤ 2^46 := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [c, kappa]
  have hlog : dyadicCeil (16 / thetaSp) ≤ 2^14 := dyadic_cutoff_bound.trans (by norm_num)
  exact (Nat.mul_le_mul hceil hlog).trans (by norm_num [N])

end PolyCounterexample.RigidityParameters
