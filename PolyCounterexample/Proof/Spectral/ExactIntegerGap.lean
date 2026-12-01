module

public import PolyCounterexample.Proof.Spectral.IntegerSpectral
public import PolyCounterexample.Solution.IntegerSpectral
public import PolyCounterexample.Proof.Spectral.MatrixFiltering
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis ThomGame.Word
open scoped BigOperators Matrix.Norms.L2Operator

/-- The common commutant, regarded as a subspace of normalized Hilbert--Schmidt space. -/
def integerCommutantHilbert {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d) :
    Submodule ℂ (FiniteMatrixHilbert d) :=
  LinearMap.ker (markovHilbertDefect U).toLinearMap

/-- Identify the integer matrix polynomial with the corresponding operator
polynomial on matrix Hilbert space. -/
theorem integer_polynomial_hilbert {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d)
    (X : CMatrix d) :
    (normalizedTrace (star X * (integerMarkovDefect U (integerMarkovDefect U X) -
      (1 / 144 : ℂ) • integerMarkovDefect U X))).re =
        (inner ℂ (finiteMatrixHilbertEquiv d X)
          (((markovHilbertDefect U) * (markovHilbertDefect U) -
            (1 / 144 : ℝ) • markovHilbertDefect U) (finiteMatrixHilbertEquiv d X))).re := by
  rw [← finiteMatrixHilbert_inner, map_sub, map_smul]
  change (inner ℂ (finiteMatrixHilbertEquiv d X)
    (finiteMatrixHilbertEquiv d (matrixMarkovDefect U (matrixMarkovDefect U X)) -
      (1 / 144 : ℂ) • finiteMatrixHilbertEquiv d (matrixMarkovDefect U X))).re = _
  rw [matrixMarkovDefect_hilbert, matrixMarkovDefect_hilbert]
  simp only [sub_apply, mul_apply_eq_comp, smul_apply, ← Complex.coe_smul]
  norm_num

theorem exact_polynomial_nonneg (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1)
    (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) :
    0 ≤ (normalizedTrace (star X * (integerMarkovDefect U (integerMarkovDefect U X) -
      (1 / 144 : ℂ) • integerMarkovDefect U X))).re := by
  have hzero (s : Fin 15) : unitaryLength (eval U (IntegerRelations.relator s)) ≤ 0 := by
    rw [hrel s, unitaryLength_one]
  simpa using hEst d U 0 le_rfl hzero X hX

namespace FiniteSpectralResolution

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
variable {T : H →L[ℂ] H} (D : FiniteSpectralResolution T ι)

/-- Every eigenvalue of a finite-dimensional operator occurs in any spectral resolution of it. -/
theorem exists_value_eq_of_hasEigenvalue {z : ℂ} (hz : Module.End.HasEigenvalue T.toLinearMap z) :
    ∃ i, (D.value i : ℂ) = z := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hex : ∃ i, D.basis.repr x i ≠ 0 := by
    by_contra h
    push Not at h
    apply hx.2
    apply D.basis.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  have he := D.coordinate x i
  have heig : T x = z • x := hx.apply_eq_smul
  rw [heig, map_smul, PiLp.smul_apply] at he
  exact (mul_right_cancel₀ hi he).symm

end FiniteSpectralResolution

/-- Exact relations force every resolved eigenvalue to be zero or lie in `[1/144, 1]`. -/
theorem exact_eigenvalue_mem (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1)
    (i : Fin (Module.finrank ℂ (FiniteMatrixHilbert d))) :
    (markovResolution U).value i = 0 ∨
      (markovResolution U).value i ∈ Set.Icc (1 / 144 : ℝ) 1 := by
  let D := markovResolution U
  let b := D.basis i
  let B := (finiteMatrixHilbertEquiv d).symm b
  have hb : b ≠ 0 := by
    intro h
    have hn := D.basis.norm_eq_one i
    rw [show D.basis i = b from rfl, h, norm_zero] at hn
    norm_num at hn
  have hB : B ≠ 0 := by
    intro h
    apply hb
    apply (finiteMatrixHilbertEquiv d).symm.injective
    simpa only [B, map_zero] using h
  have hBnorm : 0 < matrixOpNorm B := by
    change 0 < ‖B‖
    exact norm_pos_iff.mpr hB
  let c : ℝ := (matrixOpNorm B)⁻¹
  let X : CMatrix d := (c : ℂ) • B
  have hc : 0 < c := inv_pos.mpr hBnorm
  have hX : matrixOpNorm X ≤ 1 := by
    change matrixOpNorm ((c : ℂ) • B) ≤ 1
    rw [matrixOpNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    dsimp only [c]
    rw [inv_mul_cancel₀ hBnorm.ne']
  have hp := exact_polynomial_nonneg hEst U hrel X hX
  rw [integer_polynomial_hilbert, D.polynomial_formula] at hp
  have hrepr (j : Fin (Module.finrank ℂ (FiniteMatrixHilbert d))) :
      D.basis.repr (finiteMatrixHilbertEquiv d X) j = if i = j then (c : ℂ) else 0 := by
    change D.basis.repr (finiteMatrixHilbertEquiv d
      ((c : ℂ) • (finiteMatrixHilbertEquiv d).symm (D.basis i))) j = _
    rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]
    simp [D.basis.repr_self, PiLp.single_apply, eq_comm]
  simp only [FiniteSpectralResolution.weight, hrepr] at hp
  have hsum : (∑ j, ‖if i = j then (c : ℂ) else 0‖^2 *
      (D.value j^2 - (1 / 144 : ℝ) * D.value j)) =
      ‖(c : ℂ)‖^2 * (D.value i^2 - (1 / 144 : ℝ) * D.value i) := by
    calc
      _ = ‖if i = i then (c : ℂ) else 0‖^2 *
          (D.value i^2 - (1 / 144 : ℝ) * D.value i) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          simp [Ne.symm hji]
        · simp
      _ = _ := by simp
  rw [hsum] at hp
  by_cases hi : D.value i = 0
  · exact Or.inl hi
  · refine Or.inr ⟨?_, D.value_le_one (markovHilbertDefect_le_one U) i⟩
    by_contra hlow
    have hlow' : D.value i < 1 / 144 := lt_of_not_ge hlow
    have hnonneg : 0 ≤ D.value i := D.value_nonneg (markovHilbertDefect_nonneg U) i
    have hpos : 0 < D.value i := lt_of_le_of_ne hnonneg (Ne.symm hi)
    have hpoly : (D.value i)^2 - (1 / 144 : ℝ) * D.value i < 0 := by nlinarith
    have hterm : 0 ≤ c^2 * ((D.value i)^2 - (1 / 144 : ℝ) * D.value i) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] using hp
    exact (not_le_of_gt hpoly) (nonneg_of_mul_nonneg_right hterm (sq_pos_of_pos hc))

/-- The exact integer-relation spectrum is contained in `{0} ∪ [1/144, 1]`. -/
theorem exact_spectrum_subset_hilbert (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1) :
    spectrum ℂ (markovHilbertDefect U).toLinearMap ⊆
      {0} ∪ (fun r : ℝ ↦ (r : ℂ)) '' Set.Icc (1 / 144 : ℝ) 1 := by
  intro z hz
  obtain ⟨i, hi⟩ := (markovResolution U).exists_value_eq_of_hasEigenvalue
    (Module.End.HasEigenvalue.of_mem_spectrum hz)
  rcases exact_eigenvalue_mem hEst U hrel i with hzero | hpos
  · left
    simpa [hzero] using hi.symm
  · exact Or.inr ⟨(markovResolution U).value i, hpos, hi⟩

/-- Matrix form of the exact spectral inclusion from `prop:Ktransfer`. -/
theorem exact_spectrum_subset (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1) :
    spectrum ℂ (integerMarkovDefect U) ⊆
      {0} ∪ (fun r : ℝ ↦ (r : ℂ)) '' Set.Icc (1 / 144 : ℝ) 1 := by
  have hconj : (finiteMatrixHilbertEquiv d).conjAlgEquiv ℂ (integerMarkovDefect U) =
      (markovHilbertDefect U).toLinearMap := by
    ext x
    change finiteMatrixHilbertEquiv d
      (integerMarkovDefect U ((finiteMatrixHilbertEquiv d).symm x)) = markovHilbertDefect U x
    rw [show integerMarkovDefect U ((finiteMatrixHilbertEquiv d).symm x) =
      matrixMarkovDefect U ((finiteMatrixHilbertEquiv d).symm x) from rfl,
      matrixMarkovDefect_hilbert, LinearEquiv.apply_symm_apply]
  have he := AlgEquiv.spectrum_eq ((finiteMatrixHilbertEquiv d).conjAlgEquiv ℂ)
    (integerMarkovDefect U)
  rw [hconj] at he
  rw [← he]
  exact exact_spectrum_subset_hilbert hEst U hrel

/-- Characterize the Hilbert-space commutant by matrix commutation with all generators. -/
theorem mem_integerCommutantHilbert_iff {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d)
    (x : FiniteMatrixHilbert d) :
    x ∈ integerCommutantHilbert U ↔
      ∀ j, Commute (U j).val ((finiteMatrixHilbertEquiv d).symm x) := by
  change markovHilbertDefect U x = 0 ↔ _
  constructor
  · intro hx
    apply (integerMarkovDefect_eq_zero_iff U ((finiteMatrixHilbertEquiv d).symm x)).mp
    apply (finiteMatrixHilbertEquiv d).injective
    rw [show integerMarkovDefect U ((finiteMatrixHilbertEquiv d).symm x) =
      matrixMarkovDefect U ((finiteMatrixHilbertEquiv d).symm x) from rfl,
      matrixMarkovDefect_hilbert, LinearEquiv.apply_symm_apply, hx, map_zero]
  · intro hx
    have hz := (integerMarkovDefect_eq_zero_iff U ((finiteMatrixHilbertEquiv d).symm x)).mpr hx
    have he := matrixMarkovDefect_hilbert U ((finiteMatrixHilbertEquiv d).symm x)
    change finiteMatrixHilbertEquiv d (integerMarkovDefect U
      ((finiteMatrixHilbertEquiv d).symm x)) = _ at he
    rw [hz, map_zero, LinearEquiv.apply_symm_apply] at he
    exact he.symm

/-- On the orthogonal complement of the common commutant, the exact quadratic form has gap
at least `1/144`. -/
theorem exact_orthogonal_gap (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1)
    (x : FiniteMatrixHilbert d) (hx : x ∈ (integerCommutantHilbert U)ᗮ) :
    (1 / 144 : ℝ) * ‖x‖^2 ≤ (inner ℂ x (markovHilbertDefect U x)).re := by
  let D := markovResolution U
  rw [D.energy_formula, ← D.weight_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases exact_eigenvalue_mem hEst U hrel i with hzero | hpos
  · have hb : D.basis i ∈ integerCommutantHilbert U := by
      change markovHilbertDefect U (D.basis i) = 0
      rw [D.basis_eigenvector, hzero]
      simp
    have hi := (Submodule.mem_orthogonal (integerCommutantHilbert U) x).mp hx (D.basis i) hb
    have hw : D.weight x i = 0 := by
      simp [FiniteSpectralResolution.weight, D.basis.repr_apply_apply, hi]
    simp [hw]
  · change (1 / 144 : ℝ) * D.weight x i ≤ D.weight x i * D.value i
    calc
      _ = D.weight x i * (1 / 144 : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpos.1 (D.weight_nonneg x i)

/-- Matrix quadratic form on the orthogonal complement of the common commutant. -/
theorem exact_orthogonal_gap_matrix (hEst : IntegerSpectralEstimate) {d : ℕ} [NeZero d]
    (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1)
    (X : CMatrix d) (hX : finiteMatrixHilbertEquiv d X ∈ (integerCommutantHilbert U)ᗮ) :
    (1 / 144 : ℝ) * hsNorm X^2 ≤
      (normalizedTrace (star X * integerMarkovDefect U X)).re := by
  have h := exact_orthogonal_gap hEst U hrel (finiteMatrixHilbertEquiv d X) hX
  rw [finiteMatrixHilbert_norm, ← matrixMarkovDefect_hilbert, finiteMatrixHilbert_inner] at h
  exact h

/-- The proved integer spectral estimate yields the exact spectral inclusion. -/
theorem integer_exact_spectrum_subset {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1) :
    spectrum ℂ (integerMarkovDefect U) ⊆
      {0} ∪ (fun r : ℝ ↦ (r : ℂ)) '' Set.Icc (1 / 144 : ℝ) 1 :=
  exact_spectrum_subset Checked.integer_spectral_estimate U hrel

/-- The proved integer spectral estimate yields the exact `1/144` orthogonal-complement gap. -/
theorem integer_exact_orthogonal_gap {d : ℕ} [NeZero d] (U : Fin 6 → UnitaryMatrix d)
    (hrel : ∀ s, eval U (IntegerRelations.relator s) = 1)
    (X : CMatrix d) (hX : finiteMatrixHilbertEquiv d X ∈ (integerCommutantHilbert U)ᗮ) :
    (1 / 144 : ℝ) * hsNorm X^2 ≤
      (normalizedTrace (star X * integerMarkovDefect U X)).re :=
  exact_orthogonal_gap_matrix Checked.integer_spectral_estimate U hrel X hX

end PolyCounterexample.Spectral
