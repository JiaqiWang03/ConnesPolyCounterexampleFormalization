module

public import PolyCounterexample.Spec.SectionFourHaar
public import ThomGame.Analysis.MatrixContractionUnitaryPair
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Unitaries in a finite-dimensional normed star ring form a compact space. -/
theorem isCompact_unitary_of_finiteDimensional
    {R : Type*} [NormedRing R] [StarRing R] [CStarRing R] [Nontrivial R]
    [NormedSpace ℂ R] [FiniteDimensional ℂ R] : IsCompact (unitary R : Set R) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_unitary
  rw [isBounded_iff_forall_norm_le]
  exact ⟨1, fun x hx ↦ (CStarRing.norm_of_mem_unitary hx).le⟩

/-- A matrix entry is continuous on any unitary group. -/
theorem continuous_unitary_entry {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ} [Nonempty (Fin n)]
    (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (hρ : Continuous ρ) (a b : Fin n) :
    Continuous (fun g ↦ (ρ g).val a b) := by
  exact (continuous_apply b).comp ((continuous_apply a).comp
    (continuous_induced_dom.comp hρ))

/-- A continuous scalar function on a compact group is integrable for every finite measure. -/
theorem integrable_continuous_of_compactGroup {G : Type*} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    {f : G → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Schur's orthogonality relation for the defining unitary representation, proved using only
left Haar invariance. The two range hypotheses supply sign changes and row swaps. -/
theorem haar_unitary_second_moment {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ) (hρ : Continuous ρ)
    (hdiag : ∀ a : Fin n, ∃ g : G, (ρ g).val =
      Matrix.diagonal (fun x ↦ if x = a then (-1 : ℂ) else 1))
    (hswap : ∀ a c : Fin n, ∃ g : G, (ρ g).val = (Equiv.swap a c).permMatrix ℂ)
    (a c b : Fin n) :
    ∫ g, (ρ g).val a b * star ((ρ g).val c b) ∂μ =
      if a = c then (n : ℂ)⁻¹ else 0 := by
  have hint (x y z : Fin n) : Integrable
      (fun g ↦ (ρ g).val x z * star ((ρ g).val y z)) μ :=
    integrable_continuous_of_compactGroup
      (((continuous_unitary_entry ρ hρ x z).mul
        (continuous_unitary_entry ρ hρ y z).star))
  have hoff {a c : Fin n} (hac : a ≠ c) (b : Fin n) :
      ∫ g, (ρ g).val a b * star ((ρ g).val c b) ∂μ = 0 := by
    obtain ⟨g, hg⟩ := hdiag a
    apply integral_eq_zero_of_mul_left_eq_neg (μ := μ) (g := g)
    intro x
    simp [map_mul, Matrix.UnitaryGroup.mul_val, hg, Matrix.diagonal_mul, hac, Ne.symm hac]
  have hswap_integral (a c b : Fin n) :
      (∫ g, (ρ g).val a b * star ((ρ g).val a b) ∂μ) =
        ∫ g, (ρ g).val c b * star ((ρ g).val c b) ∂μ := by
    obtain ⟨g, hg⟩ := hswap a c
    rw [← integral_mul_left_eq_self (μ := μ)
      (fun x ↦ (ρ x).val a b * star ((ρ x).val a b)) g]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul, Matrix.UnitaryGroup.mul_val, hg]
    have ha : ((Equiv.swap a c).permMatrix ℂ * (ρ x).val) a b = (ρ x).val c b := by
      rw [PEquiv.toMatrix_mul_apply]
      simp
    rw [ha]
  by_cases hac : a = c
  · subst c
    have hsum : (n : ℂ) * ∫ g, (ρ g).val a b * star ((ρ g).val a b) ∂μ = 1 := by
      calc
        _ = ∑ _x : Fin n, ∫ g, (ρ g).val a b * star ((ρ g).val a b) ∂μ := by simp
        _ = ∑ x : Fin n, ∫ g, (ρ g).val x b * star ((ρ g).val x b) ∂μ := by
          exact Finset.sum_congr rfl fun x _ ↦ hswap_integral a x b
        _ = ∫ g, ∑ x : Fin n, (ρ g).val x b * star ((ρ g).val x b) ∂μ := by
          rw [integral_finset_sum]
          exact fun x _ ↦ hint x x b
        _ = ∫ _g : G, (1 : ℂ) ∂μ := by
          apply integral_congr_ae
          filter_upwards with g
          have hu := Matrix.UnitaryGroup.star_mul_self (ρ g)
          have hbb := congrFun (congrFun hu b) b
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            mul_comm] using hbb
        _ = 1 := by simp
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    rw [if_pos rfl]
    apply (mul_left_cancel₀ hn')
    rw [hsum, mul_inv_cancel₀ hn']
  · rw [if_neg hac]
    exact hoff hac b

/-- The second-moment formula for one fixed column of a unitary representation. -/
theorem haar_unitary_column_moment {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous ρ)
    (hdiag : ∀ a : Fin n, ∃ g : G, (ρ g).val =
      Matrix.diagonal (fun x ↦ if x = a then (-1 : ℂ) else 1))
    (hswap : ∀ a c : Fin n, ∃ g : G, (ρ g).val = (Equiv.swap a c).permMatrix ℂ)
    (X : Fin n → ℂ) (b : Fin n) :
    ∫ g, star (∑ a, (ρ g).val a b * X a) * (∑ a, (ρ g).val a b * X a) ∂μ =
      (n : ℂ)⁻¹ * ∑ a, star (X a) * X a := by
  have hm := haar_unitary_second_moment μ hn ρ hρ hdiag hswap
  have hentry (a c : Fin n) : Continuous
      (fun g ↦ (ρ g).val a b * star ((ρ g).val c b)) :=
    (continuous_unitary_entry ρ hρ a b).mul (continuous_unitary_entry ρ hρ c b).star
  calc
    _ = ∫ g, ∑ a, ∑ c, (star (X c) * X a) *
        ((ρ g).val a b * star ((ρ g).val c b)) ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ a, ∑ c, ∫ g, (star (X c) * X a) *
        ((ρ g).val a b * star ((ρ g).val c b)) ∂μ := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro a _
        rw [integral_finsetSum]
        exact fun c _ ↦ (integrable_continuous_of_compactGroup (hentry a c)).const_mul _
      · exact fun a _ ↦ integrable_finsetSum _ fun c _ ↦
          (integrable_continuous_of_compactGroup (hentry a c)).const_mul _
    _ = ∑ a, ∑ c, (star (X c) * X a) *
        ∫ g, (ρ g).val a b * star ((ρ g).val c b) ∂μ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro c _
      rw [integral_const_mul]
    _ = _ := by
      simp_rw [hm]
      simp [Finset.mul_sum, mul_comm]

/-- Real energy form of `haar_unitary_column_moment`. -/
theorem haar_unitary_column_energy {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous ρ)
    (hdiag : ∀ a : Fin n, ∃ g : G, (ρ g).val =
      Matrix.diagonal (fun x ↦ if x = a then (-1 : ℂ) else 1))
    (hswap : ∀ a c : Fin n, ∃ g : G, (ρ g).val = (Equiv.swap a c).permMatrix ℂ)
    (X : Fin n → ℂ) (b : Fin n) :
    ∫ g, ‖∑ a, (ρ g).val a b * X a‖ ^ 2 ∂μ =
      (n : ℝ)⁻¹ * ∑ a, ‖X a‖ ^ 2 := by
  let z : G → ℂ := fun g ↦ ∑ a, (ρ g).val a b * X a
  have hz : Continuous z := continuous_finset_sum _ fun a _ ↦
    (continuous_unitary_entry ρ hρ a b).mul continuous_const
  have hc := haar_unitary_column_moment μ hn ρ hρ hdiag hswap X b
  change (∫ g, star (z g) * z g ∂μ) = _ at hc
  have hr := congrArg (RCLike.re : ℂ → ℝ) hc
  rw [← integral_re (𝕜 := ℂ) (f := fun g ↦ star (z g) * z g)
    (integrable_continuous_of_compactGroup (hz.star.mul hz))] at hr
  simp only [RCLike.re_eq_complex_re, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq] at hr
  change (∫ g, ‖z g‖ ^ 2 ∂μ) = _
  norm_cast at hr ⊢
  have hnr : ((n : ℂ)⁻¹).re = (n : ℝ)⁻¹ := by
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  have hni : ((n : ℂ)⁻¹).im = 0 := by
    simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, hnr, hni, zero_mul, sub_zero, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re] at hr
  exact hr

/-- The sign-change unitary used to kill off-diagonal second moments. -/
def matrixSignUnitary {n : ℕ} (a : Fin n) : Matrix.unitaryGroup (Fin n) ℂ := by
  let f : Fin n → ℂ := fun x ↦ if x = a then -1 else 1
  have hs : star (Matrix.diagonal f) = Matrix.diagonal (star f) := by
    ext x y
    by_cases h : x = y
    · subst y
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    · simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  refine ⟨Matrix.diagonal f, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [hs, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hx : x = a <;> simp [f, hx]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- The row-swap unitary used to identify diagonal second moments. -/
def matrixSwapUnitary {n : ℕ} (a c : Fin n) : Matrix.unitaryGroup (Fin n) ℂ := by
  refine ⟨(Equiv.swap a c).permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- The defining representation of the unitary group in one simple summand. -/
def matrixStarBlockUnitaryRepresentation {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count) :
    unitary B →* Matrix.unitaryGroup (Fin (Q.size j)) ℂ where
  toFun u := by
    have hu : Q.equiv u.val ∈ unitary ((j : Fin Q.count) → CMatrix (Q.size j)) :=
      Unitary.map_mem Q.equiv.toStarAlgHom u.prop
    exact ⟨Q.equiv u.val j, ⟨congrFun hu.1 j, congrFun hu.2 j⟩⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext
    simp

/-- A unitary in one summand lifts to a unitary of the whole algebra. -/
def matrixStarBlockLiftUnitary {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count)
    (U : Matrix.unitaryGroup (Fin (Q.size j)) ℂ) : unitary B := by
  let X : (j : Fin Q.count) → CMatrix (Q.size j) := Function.update 1 j U.val
  have hX : X ∈ unitary ((j : Fin Q.count) → CMatrix (Q.size j)) := by
    constructor
    · ext k a b
      by_cases hk : k = j
      · subst k
        simpa [X] using congrFun (congrFun U.prop.1 a) b
      · simp [X, hk]
    · ext k a b
      by_cases hk : k = j
      · subst k
        simpa [X] using congrFun (congrFun U.prop.2 a) b
      · simp [X, hk]
  exact ⟨Q.equiv.symm X, Unitary.map_mem Q.equiv.symm.toStarAlgHom hX⟩

@[simp] theorem matrixStarBlockLiftUnitary_apply {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count)
    (U : Matrix.unitaryGroup (Fin (Q.size j)) ℂ) :
    matrixStarBlockUnitaryRepresentation B Q j (matrixStarBlockLiftUnitary B Q j U) = U := by
  apply Subtype.ext
  simp [matrixStarBlockUnitaryRepresentation, matrixStarBlockLiftUnitary]

/-- Continuity of a simple-summand unitary representation. -/
theorem continuous_matrixStarBlockUnitaryRepresentation {d : ℕ}
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count) :
    Continuous (matrixStarBlockUnitaryRepresentation B Q j) := by
  let F : B →ₗ[ℂ] CMatrix (Q.size j) :=
    (LinearMap.proj j).comp Q.equiv.toAlgEquiv.toLinearEquiv.toLinearMap
  apply continuous_induced_rng.mpr
  have hval : Continuous (fun u : unitary B ↦ u.val) := continuous_subtype_val
  change Continuous (fun u : unitary B ↦ Q.equiv u.val j)
  exact F.continuous_of_finiteDimensional.comp hval

/-- Sign changes and row swaps belong to every simple-summand representation. -/
theorem matrixStarBlockUnitaryRepresentation_has_symmetries {d : ℕ}
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count) :
    (∀ a : Fin (Q.size j), ∃ g : unitary B,
      (matrixStarBlockUnitaryRepresentation B Q j g).val =
        Matrix.diagonal (fun x ↦ if x = a then (-1 : ℂ) else 1)) ∧
    (∀ a c : Fin (Q.size j), ∃ g : unitary B,
      (matrixStarBlockUnitaryRepresentation B Q j g).val = (Equiv.swap a c).permMatrix ℂ) := by
  constructor
  · intro a
    exact ⟨matrixStarBlockLiftUnitary B Q j (matrixSignUnitary a), by simp [matrixSignUnitary]⟩
  · intro a c
    exact ⟨matrixStarBlockLiftUnitary B Q j (matrixSwapUnitary a c), by simp [matrixSwapUnitary]⟩

/-- Haar second moments in a simple summand of a matrix star algebra. -/
theorem matrixStarBlock_haar_column_energy {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (j : Fin Q.count)
    [MeasurableSpace (unitary B)] [MeasurableMul (unitary B)] [OpensMeasurableSpace (unitary B)]
    [CompactSpace (unitary B)] (μ : Measure (unitary B))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (X : Fin (Q.size j) → ℂ) (b : Fin (Q.size j)) :
    ∫ u, ‖∑ a, (matrixStarBlockUnitaryRepresentation B Q j u).val a b * X a‖ ^ 2 ∂μ =
      (Q.size j : ℝ)⁻¹ * ∑ a, ‖X a‖ ^ 2 := by
  letI : Nonempty (Fin (Q.size j)) := Fin.pos_iff_nonempty.mp (Q.size_pos j)
  have hs := matrixStarBlockUnitaryRepresentation_has_symmetries B Q j
  exact haar_unitary_column_energy μ (Q.size_pos j)
    (matrixStarBlockUnitaryRepresentation B Q j)
    (continuous_matrixStarBlockUnitaryRepresentation B Q j) hs.1 hs.2 X b

end PolyCounterexample.Blueprint

