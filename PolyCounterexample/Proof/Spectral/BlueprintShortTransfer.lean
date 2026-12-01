module

public import PolyCounterexample.Proof.Spectral.MatrixWordRepresentation
public import PolyCounterexample.Spec.IntegerSpectral
public import PolyCounterexample.Proof.Certificates.ShortArea
public import ThomGame.Analysis.LazyHilbertAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis ThomGame.Word
open PolyCounterexample.Spectral
open scoped BigOperators Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance : Algebra ℚ (H →ₗ[ℂ] H) := Algebra.restrictScalars ℚ ℂ _

/-- The unitary representation of the free group, regarded as linear endomorphisms. -/
def shortWordHom (U : Fin 6 → H ≃ₗᵢ[ℂ] H) : CertificateWord →* (H →ₗ[ℂ] H) where
  toFun u := (FreeGroup.lift U u).toLinearEquiv.toLinearMap
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

/-- Evaluation of the rational group algebra in that representation. -/
def shortEval (U : Fin 6 → H ≃ₗᵢ[ℂ] H) : CertificateRing →ₐ[ℚ] (H →ₗ[ℂ] H) :=
  MonoidAlgebra.lift ℚ (H →ₗ[ℂ] H) CertificateWord (shortWordHom U)

/-- `I - T` on the Hilbert space on which the free group acts. -/
def shortDefect (U : Fin 6 → H ≃ₗᵢ[ℂ] H) : H →ₗ[ℂ] H :=
  LinearMap.id - (lazyHilbertAverage U).toLinearMap

/-- The real quadratic pairing associated to a free-group word. -/
def shortPairing (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (u : CertificateWord) : ℝ :=
  (inner ℂ y (shortWordHom U u y)).re

@[simp] theorem shortWordHom_apply (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (u : CertificateWord)
    (y : H) :
    shortWordHom U u y = FreeGroup.lift U u y := rfl

@[simp] theorem shortDefect_apply (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) :
    shortDefect U y = y - lazyHilbertAverage U y := rfl

@[simp] theorem shortEval_single (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (u : CertificateWord)
    (c : ℚ) :
    shortEval U (MonoidAlgebra.single u c) = c • shortWordHom U u :=
  MonoidAlgebra.lift_single _ _ _

theorem shortEval_form (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H) (p : CertificateRing) :
    (inner ℂ y (shortEval U p y)).re =
      ∑ u ∈ p.coeff.support, (p.coeff u : ℝ) * shortPairing U y u := by
  classical
  simp only [shortEval, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply,
    inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u hu
  change (inner ℂ y ((p.coeff u : ℂ) • shortWordHom U u y)).re = _
  rw [inner_smul_right]
  simp [shortPairing]

theorem shortEval_delta (U : Fin 6 → H ≃ₗᵢ[ℂ] H) :
    shortEval U certificateDelta = (24 : ℂ) • shortDefect U := by
  ext y
  simp [certificateDelta, shortEval, shortWordHom, shortDefect, map_ofNat,
    lazyHilbertAverage_apply, lazyMarkovWeight]
  module

/-- The vector whose squared norm evaluates one Hermitian square. -/
def shortSquareVector (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (q : CertificateWord →₀ ℤ)
    (y : H) : H :=
  ∑ u ∈ q.support, (q u : ℂ) • shortWordHom U u y

theorem shortWordHom_inv_mul_inner (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (u v : CertificateWord) :
    inner ℂ y (shortWordHom U (u⁻¹ * v) y) =
      inner ℂ (shortWordHom U u y) (shortWordHom U v y) := by
  change inner ℂ y (FreeGroup.lift U (u⁻¹ * v) y) = _
  rw [map_mul, map_inv]
  exact ((FreeGroup.lift U u).inner_map_eq_flip y (FreeGroup.lift U v y)).symm

theorem shortEval_square_form (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (q : CertificateWord →₀ ℤ)
    (y : H) :
    (inner ℂ y (shortEval U (certificateSquare q) y)).re = ‖shortSquareVector U q y‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (shortSquareVector U q y)]
  simp only [certificateSquare, map_sum, shortEval_single, LinearMap.sum_apply, inner_sum,
    shortSquareVector, sum_inner, inner_smul_left, inner_smul_right, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum, ← Complex.re_sum]
  simp only [Complex.re_sum, RCLike.re_to_complex]
  apply Finset.sum_congr rfl
  intro v hv
  change (inner ℂ y ((((q u : ℚ) * (q v : ℚ) : ℚ) : ℂ) •
    shortWordHom U (u⁻¹ * v) y)).re = _
  simp only [Rat.cast_mul, Rat.cast_intCast, inner_smul_right]
  rw [shortWordHom_inv_mul_inner]
  have hs : (inner ℂ (FreeGroup.lift U v y) (FreeGroup.lift U u y)).re =
      (inner ℂ (FreeGroup.lift U u y) (FreeGroup.lift U v y)).re := by
    simpa only [RCLike.re_to_complex] using
      (inner_re_symm (𝕜 := ℂ) (FreeGroup.lift U v y) (FreeGroup.lift U u y))
  simp [Complex.mul_re]
  rw [hs]
  ring

theorem shortEval_square_nonneg (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (q : CertificateWord →₀ ℤ)
    (y : H) : 0 ≤ (inner ℂ y (shortEval U (certificateSquare q) y)).re := by
  rw [shortEval_square_form]
  positivity

theorem short_residual_regroup (z : CertificateWord →₀ ℚ)
    (rep : Matrix.SpecialLinearGroup (Fin 3) ℤ → CertificateWord)
    (hzero : ∀ u ∈ z.support,
      (∑ v ∈ z.support.filter (fun v ↦ certificateImage v = certificateImage u), z v) = 0)
    (A : CertificateWord → ℝ) :
    (∑ u ∈ z.support, (z u : ℝ) * A u) =
      ∑ u ∈ z.support.filter (fun u ↦ u ≠ rep (certificateImage u)),
        (z u : ℝ) * (A u - A (rep (certificateImage u))) := by
  classical
  let t := z.support.image certificateImage
  have hmaps : ∀ u ∈ z.support, certificateImage u ∈ t := by
    intro u hu
    exact Finset.mem_image_of_mem _ hu
  have hrepzero : (∑ u ∈ z.support, (z u : ℝ) * A (rep (certificateImage u))) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps
      (fun u ↦ (z u : ℝ) * A (rep (certificateImage u)))]
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    have hz : (∑ v ∈ z.support.filter (fun v ↦ certificateImage v = certificateImage u),
        (z v : ℝ)) = 0 := by
      exact_mod_cast hzero u hu
    calc
      _ = (∑ v ∈ z.support.filter (fun v ↦ certificateImage v = certificateImage u),
          (z v : ℝ)) * A (rep (certificateImage u)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [hv.2]
      _ = 0 := by rw [hz, zero_mul]
  have hall : (∑ u ∈ z.support, (z u : ℝ) * A u) =
      ∑ u ∈ z.support, (z u : ℝ) * (A u - A (rep (certificateImage u))) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hrepzero, sub_zero]
  have heqzero : (∑ u ∈ z.support.filter (fun u ↦ u = rep (certificateImage u)),
      (z u : ℝ) * (A u - A (rep (certificateImage u)))) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.mem_filter] at hu
    have he : A u = A (rep (certificateImage u)) := congrArg A hu.2
    rw [he, sub_self, mul_zero]
  have hsplit := Finset.sum_filter_add_sum_filter_not z.support
    (fun u ↦ u = rep (certificateImage u))
    (fun u ↦ (z u : ℝ) * (A u - A (rep (certificateImage u))))
  rw [heqzero, zero_add] at hsplit
  exact hall.trans hsplit.symm

theorem short_residual_form_lower_bound (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (p : CertificateRing)
    (rep : Matrix.SpecialLinearGroup (Fin 3) ℤ → CertificateWord)
    (hzero : ∀ u ∈ p.coeff.support,
      (∑ v ∈ p.coeff.support.filter
        (fun v ↦ certificateImage v = certificateImage u), p.coeff v) = 0)
    (ε B : ℝ)
    (hpair : ∀ u ∈ p.coeff.support,
      |shortPairing U y u - shortPairing U y (rep (certificateImage u))| ≤ 26 * ε)
    (hbudget : (∑ u ∈ p.coeff.support.filter (fun u ↦ u ≠ rep (certificateImage u)),
      |(p.coeff u : ℝ)|) = B) :
    -26 * ε * B ≤ (inner ℂ y (shortEval U p y)).re := by
  classical
  rw [shortEval_form, short_residual_regroup p.coeff rep hzero]
  have hterm (u : CertificateWord)
      (hu : u ∈ p.coeff.support.filter (fun u ↦ u ≠ rep (certificateImage u))) :
      -(|p.coeff u| * (26 * ε)) ≤
        (p.coeff u : ℝ) * (shortPairing U y u - shortPairing U y (rep (certificateImage u))) := by
    have hd := hpair u (Finset.mem_filter.mp hu).1
    have hb : |(p.coeff u : ℝ) *
        (shortPairing U y u - shortPairing U y (rep (certificateImage u)))| ≤
        |p.coeff u| * (26 * ε) := by
      rw [abs_mul, Rat.cast_abs]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    have hn := (abs_le.mp hb).1
    simpa only [Rat.cast_abs] using hn
  calc
    -26 * ε * B = ∑ u ∈ p.coeff.support.filter (fun u ↦ u ≠ rep (certificateImage u)),
        -(|p.coeff u| * (26 * ε)) := by
      rw [← hbudget, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      simp only [Rat.cast_abs]
      ring
    _ ≤ _ := Finset.sum_le_sum fun u hu ↦ hterm u hu

/-- The quadratic operator `L² - L/144`, written using linear-map composition. -/
def shortTarget (U : Fin 6 → H ≃ₗᵢ[ℂ] H) : H →ₗ[ℂ] H :=
  shortDefect U * shortDefect U - (1 / 144 : ℂ) • shortDefect U

theorem shortEval_laplacian (U : Fin 6 → H ≃ₗᵢ[ℂ] H) :
    shortEval U ((1 / 24^2 : ℚ) •
      (certificateDelta^2 - (1 / 6 : ℚ) • certificateDelta)) = shortTarget U := by
  simp only [map_smul, map_sub, map_pow, shortEval_delta]
  ext y
  simp only [shortTarget, pow_two]
  change ((1 / (24 * 24) : ℚ) •
    ((24 : ℂ) • shortDefect U * (24 : ℂ) • shortDefect U -
      (1 / 6 : ℚ) • ((24 : ℂ) • shortDefect U))) y = _
  change (((1 / (24 * 24) : ℚ) : ℂ)) •
    (((24 : ℂ) • shortDefect U * (24 : ℂ) • shortDefect U -
      (1 / 6 : ℚ) • ((24 : ℂ) • shortDefect U)) y) = _
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
  change (((1 / (24 * 24) : ℚ) : ℂ)) •
    ((24 : ℂ) • shortDefect U ((24 : ℂ) • shortDefect U y) -
      (((1 / 6 : ℚ) : ℂ)) • ((24 : ℂ) • shortDefect U y)) = _
  norm_num
  module

theorem shortRatSmul_form (c : ℚ) (A : H →ₗ[ℂ] H) (y : H) :
    (inner ℂ y ((c • A) y)).re = (c : ℝ) * (inner ℂ y (A y)).re := by
  change (inner ℂ y ((c : ℂ) • A y)).re = _
  rw [inner_smul_right]
  simp

/-- Abstract transfer from certificate data and a word-pairing error bound. -/
theorem short_certificate_hilbert_estimate (U : Fin 6 → H ≃ₗᵢ[ℂ] H) (y : H)
    (a : Fin 3263 → ℚ) (q : Fin 3263 → CertificateWord →₀ ℤ)
    (rep : Matrix.SpecialLinearGroup (Fin 3) ℤ → CertificateWord)
    (ha : ∀ i, 0 < a i)
    (hzero : ∀ u ∈ (certificateResidual a q).coeff.support,
      (∑ v ∈ (certificateResidual a q).coeff.support.filter
        (fun v ↦ certificateImage v = certificateImage u),
        (certificateResidual a q).coeff v) = 0)
    (ε B : ℝ)
    (hpair : ∀ u ∈ (certificateResidual a q).coeff.support,
      |shortPairing U y u - shortPairing U y (rep (certificateImage u))| ≤ 26 * ε)
    (hbudget : (∑ u ∈ (certificateResidual a q).coeff.support.filter
      (fun u ↦ u ≠ rep (certificateImage u)),
      |((certificateResidual a q).coeff u : ℝ)|) = B) :
    -26 * ε * B ≤
      (inner ℂ y (shortTarget U y)).re := by
  classical
  have hr := short_residual_form_lower_bound U y (certificateResidual a q) rep hzero ε B
    hpair hbudget
  have hs : 0 ≤ ∑ i, (a i : ℝ) *
      (inner ℂ y (shortEval U (certificateSquare (q i)) y)).re := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Rat.cast_pos.mpr (ha i)).le (shortEval_square_nonneg U (q i) y)
  have heval : shortEval U (certificateResidual a q) +
      ∑ i, a i • shortEval U (certificateSquare (q i)) = shortTarget U := by
    rw [certificateResidual, map_sub, shortEval_laplacian, map_sum]
    simp only [map_smul]
    abel
  have he := congrArg (fun A : H →ₗ[ℂ] H ↦ (inner ℂ y (A y)).re) heval
  simp only [LinearMap.add_apply, LinearMap.sum_apply, inner_add_right, inner_sum,
    Complex.add_re, Complex.re_sum, shortRatSmul_form] at he
  linarith

variable {d : ℕ} [NeZero d]

theorem conjugation_freeGroup (U : Fin 6 → UnitaryMatrix d) (u : CertificateWord) :
    FreeGroup.lift (conjugationTuple U) u = conjugationHom (FreeGroup.lift U u) := by
  change FreeGroup.lift (conjugationTuple U) u =
    (conjugationHom.comp (FreeGroup.lift U)) u
  congr 1
  ext i
  simp [conjugationTuple, conjugationHom, FreeGroup.of, FreeGroup.lift_mk]

theorem short_matrix_pairing_error (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)
    (hX : matrixOpNorm X ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (hrel : ∀ s, unitaryLength (eval U (IntegerRelations.relator s)) ≤ ε)
    (u v : CertificateWord) (l : List RelatorFactor) (hl : l.length ≤ 13)
    (hword : (l.map RelatorFactor.word).prod = v⁻¹ * u) :
    |shortPairing (conjugationTuple U) (finiteMatrixHilbertEquiv d X) u -
      shortPairing (conjugationTuple U) (finiteMatrixHilbertEquiv d X) v| ≤ 26 * ε := by
  have ha := short_area_bound (Certificate.matrixInvariantLength d) U hε hrel u v l hl hword
  change unitaryLength (FreeGroup.lift U (v⁻¹ * u)) ≤ 13 * ε at ha
  have hd : unitaryDist (FreeGroup.lift U u) (FreeGroup.lift U v) =
      unitaryLength (FreeGroup.lift U (v⁻¹ * u)) := by
    rw [unitaryDist_eq_length]
    have hc := unitaryLength_conj (FreeGroup.lift U v) (FreeGroup.lift U (v⁻¹ * u))
    simp only [map_mul, map_inv] at hc ⊢
    rw [← hc]
    congr 1
    group
  have he := conjugation_inner_error (FreeGroup.lift U u) (FreeGroup.lift U v) X hX
  change |(inner ℂ (finiteMatrixHilbertEquiv d X)
      (FreeGroup.lift (conjugationTuple U) u (finiteMatrixHilbertEquiv d X))).re -
    (inner ℂ (finiteMatrixHilbertEquiv d X)
      (FreeGroup.lift (conjugationTuple U) v (finiteMatrixHilbertEquiv d X))).re| ≤ _
  rw [conjugation_freeGroup, conjugation_freeGroup]
  exact he.trans (by rw [hd]; linarith)

/-- Proposition 4.2, with the new short integer certificate as the only certificate input. -/
theorem integerSpectralEstimate_of_shortIntegerCertificate
    (hcert : ShortIntegerCertificate) : IntegerSpectralEstimate := by
  classical
  intro d _ U ε hε hrel X hX
  obtain ⟨a, q, ha, rep, hrep, hbudget⟩ := hcert
  let V := conjugationTuple U
  let y := finiteMatrixHilbertEquiv d X
  have hzero : ∀ u ∈ (certificateResidual a q).coeff.support,
      (∑ v ∈ (certificateResidual a q).coeff.support.filter
        (fun v ↦ certificateImage v = certificateImage u),
        (certificateResidual a q).coeff v) = 0 := by
    intro u hu
    exact (hrep u hu).2.2.1
  have hpair : ∀ u ∈ (certificateResidual a q).coeff.support,
      |shortPairing V y u - shortPairing V y (rep (certificateImage u))| ≤ 26 * ε := by
    intro u hu
    obtain ⟨l, hl, hword⟩ := (hrep u hu).2.2.2
    exact short_matrix_pairing_error U X hX ε hε hrel u (rep (certificateImage u)) l hl hword
  have hbudgetR : (∑ u ∈ (certificateResidual a q).coeff.support.filter
      (fun u ↦ u ≠ rep (certificateImage u)),
      |((certificateResidual a q).coeff u : ℝ)|) = (shortCertificateBudget : ℝ) := by
    exact_mod_cast hbudget
  have hc := short_certificate_hilbert_estimate V y a q rep ha hzero ε
    (shortCertificateBudget : ℝ) hpair hbudgetR
  have hB : (shortCertificateBudget : ℝ) ≤ 1 := by
    exact_mod_cast shortCertificateBudget_lt_one.le
  have hlo : -26 * ε ≤ -26 * ε * (shortCertificateBudget : ℝ) := by
    nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) hε]
  have hdefect (Z : CMatrix d) : shortDefect V (finiteMatrixHilbertEquiv d Z) =
      finiteMatrixHilbertEquiv d (integerMarkovDefect U Z) := by
    change finiteMatrixHilbertEquiv d Z -
      lazyHilbertAverage V (finiteMatrixHilbertEquiv d Z) = _
    change finiteMatrixHilbertEquiv d Z -
      lazyHilbertAverage (fun j ↦ matrixConjugationHilbertEquiv (U j))
        (finiteMatrixHilbertEquiv d Z) = _
    rw [← matrixLazyMarkov_hilbert, ← map_sub]
    rfl
  have htarget : shortTarget V y = finiteMatrixHilbertEquiv d
      (integerMarkovDefect U (integerMarkovDefect U X) -
        (1 / 144 : ℂ) • integerMarkovDefect U X) := by
    change shortDefect V (shortDefect V y) - (1 / 144 : ℂ) • shortDefect V y = _
    rw [hdefect, hdefect, map_sub, map_smul]
  rw [← finiteMatrixHilbert_inner, ← htarget]
  exact hlo.trans hc

#print axioms integerSpectralEstimate_of_shortIntegerCertificate

end PolyCounterexample.Blueprint
