module

public import PolyCounterexample.Proof.Quartic.MatrixEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]
variable (xs : Fin 37 → CMatrix d)

theorem residual_sum_nonnegative : 0 ≤ (quadraticEquations.map (residualEnergy xs)).sum := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨LR,_,rfl⟩ := List.mem_map.mp ha
  exact residualEnergy_nonnegative xs LR

theorem unitarity_sum_nonnegative : 0 ≤ (penalizedSymbols.map (fun u =>
    hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u))^2)).sum := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  positivity

theorem residualEnergy_le_total (LR : ShortWord × ShortWord) (hLR : LR ∈ quadraticEquations) :
    residualEnergy xs LR ≤ quarticEnergy xs := by
  have hs : residualEnergy xs LR ≤ (quadraticEquations.map (residualEnergy xs)).sum := by
    apply List.single_le_sum
    · intro a ha
      obtain ⟨lr,_,rfl⟩ := List.mem_map.mp ha
      exact residualEnergy_nonnegative xs lr
    · exact List.mem_map.mpr ⟨LR,hLR,rfl⟩
  have hn := unitarity_sum_nonnegative xs
  unfold quarticEnergy
  nlinarith [sq_nonneg (hsNorm (evalGaussian xs selectorPolynomial)),
    sq_nonneg (hsNorm (1-evalGaussian xs (dictionary D.sz)^2))]

theorem selectorEnergy_le_total : 26*hsNorm (evalGaussian xs selectorPolynomial)^2 ≤ quarticEnergy xs := by
  have hr := residual_sum_nonnegative xs
  have hu := unitarity_sum_nonnegative xs
  unfold quarticEnergy
  nlinarith [sq_nonneg (hsNorm (1-evalGaussian xs (dictionary D.sz)^2))]

theorem unitaryEnergy_le_total (u : Symbol) (hu : u ∈ penalizedSymbols) :
    7*hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u))^2 ≤ quarticEnergy xs := by
  have hs : hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u))^2 ≤
      (penalizedSymbols.map (fun v => hsNorm (1-star (evalGaussian xs (dictionary v))*evalGaussian xs (dictionary v))^2)).sum := by
    apply List.single_le_sum
    · intro a ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
      positivity
    · exact List.mem_map.mpr ⟨u,hu,rfl⟩
  have hr := residual_sum_nonnegative xs
  unfold quarticEnergy
  nlinarith [sq_nonneg (hsNorm (evalGaussian xs selectorPolynomial)),
    sq_nonneg (hsNorm (1-evalGaussian xs (dictionary D.sz)^2))]

theorem selectorUnitaryEnergy_le_total :
    325*hsNorm (1-evalGaussian xs (dictionary D.sz)^2)^2 ≤ quarticEnergy xs := by
  have hr := residual_sum_nonnegative xs
  have hu := unitarity_sum_nonnegative xs
  unfold quarticEnergy
  nlinarith [sq_nonneg (hsNorm (evalGaussian xs selectorPolynomial))]

variable (hxs : ∀ j, star (xs j) = xs j)

include hxs in
/-- The explicit energy functional is fourteen times the normalized quartic penalty. -/
theorem quarticEnergy_eq_rho : quarticEnergy xs = 14*quarticRho xs := by
  rw [quarticRho,q14_trace_energy xs hxs]
  ring

include hxs in
/-- Bound each raw quadratic residual by the square root of the quartic penalty. -/
theorem rawResidual_bound (LR : ShortWord × ShortWord) (hLR : LR ∈ quadraticEquations) :
    hsNorm (matrixShort xs LR.1-matrixShort xs LR.2) ≤ Real.sqrt (quarticRho xs) := by
  apply Real.le_sqrt_of_sq_le
  have h := residualEnergy_le_total xs LR hLR
  rw [quarticEnergy_eq_rho xs hxs] at h
  have hL := balanceEnergy_nonnegative xs LR.1
  have hR := balanceEnergy_nonnegative xs LR.2
  unfold residualEnergy at h
  linarith

include hxs in
theorem rawSelector_bound :
    hsNorm (evalGaussian xs selectorPolynomial) ≤ Real.sqrt (7/13 : ℝ)*Real.sqrt (quarticRho xs) := by
  have h := selectorEnergy_le_total xs
  rw [quarticEnergy_eq_rho xs hxs] at h
  calc
    _ ≤ Real.sqrt ((7/13 : ℝ)*quarticRho xs) := Real.le_sqrt_of_sq_le (by linarith)
    _ = _ := Real.sqrt_mul (by norm_num) _

include hxs in
theorem penalizedUnitary_bound (u : Symbol) (hu : u ∈ penalizedSymbols) :
    hsNorm (1-star (evalGaussian xs (dictionary u))*evalGaussian xs (dictionary u)) ≤ Real.sqrt (2*quarticRho xs) := by
  apply Real.le_sqrt_of_sq_le
  have h := unitaryEnergy_le_total xs u hu
  rw [quarticEnergy_eq_rho xs hxs] at h
  linarith

include hxs in
theorem selectorUnitary_bound :
    hsNorm (1-star (evalGaussian xs (dictionary D.sz))*evalGaussian xs (dictionary D.sz)) ≤ Real.sqrt (2*quarticRho xs) := by
  have hs : star (evalGaussian xs (dictionary D.sz)) = evalGaussian xs (dictionary D.sz) := by
    change star (evalGaussian xs (T 34)) = evalGaussian xs (T 34)
    rw [evalGaussian_T]
    exact hxs 34
  rw [hs,← pow_two]
  apply Real.le_sqrt_of_sq_le
  have h := selectorUnitaryEnergy_le_total xs
  rw [quarticEnergy_eq_rho xs hxs] at h
  nlinarith [quarticRho_nonnegative xs hxs,sq_nonneg (hsNorm (1-evalGaussian xs (dictionary D.sz)^2))]

include hxs in
theorem rawBalance_bound (a b : Letter)
    (hw : ∃ LR ∈ quadraticEquations, LR.1 = ShortWord.two a b ∨ LR.2 = ShortWord.two a b) :
    hsNorm (star (matrixLetter xs a)*matrixLetter xs a-matrixLetter xs b*star (matrixLetter xs b)) ≤
      Real.sqrt (2*quarticRho xs) := by
  obtain ⟨LR,hLR,hw⟩ := hw
  have h := residualEnergy_le_total xs LR hLR
  rw [quarticEnergy_eq_rho xs hxs] at h
  have hL := balanceEnergy_nonnegative xs LR.1
  have hR := balanceEnergy_nonnegative xs LR.2
  have hr := sq_nonneg (hsNorm (matrixShort xs LR.1-matrixShort xs LR.2))
  unfold residualEnergy at h
  apply Real.le_sqrt_of_sq_le
  rcases hw with hw | hw <;> rw [hw,balanceEnergy] at h <;> rw [hw] at hr <;> linarith

end PolyCounterexample.Quartic
