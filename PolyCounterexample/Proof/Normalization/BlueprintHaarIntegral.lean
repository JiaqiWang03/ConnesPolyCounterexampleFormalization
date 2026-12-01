module

public import PolyCounterexample.Proof.Normalization.BlueprintHaarMoments
public import ThomGame.Analysis.MatrixStinespringAveraging

@[expose] public noncomputable section
namespace PolyCounterexample.Blueprint

open ThomGame.Analysis MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- All second moments of the defining representation, including different columns. -/
theorem haar_unitary_second_moment_general {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] [CompactSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} [Nonempty (Fin n)] (hn : 0 < n) (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hρ : Continuous ρ)
    (hdiag : ∀ a : Fin n, ∃ g : G, (ρ g).val =
      Matrix.diagonal (fun x ↦ if x = a then (-1 : ℂ) else 1))
    (hswap : ∀ a c : Fin n, ∃ g : G, (ρ g).val = (Equiv.swap a c).permMatrix ℂ)
    (a c b f : Fin n) :
    ∫ g, (ρ g).val a b * star ((ρ g).val c f) ∂μ =
      if a = c ∧ b = f then (n : ℂ)⁻¹ else 0 := by
  have hint (x y z w : Fin n) : Integrable
      (fun g ↦ (ρ g).val x z * star ((ρ g).val y w)) μ :=
    integrable_continuous_of_compactGroup
      (((continuous_unitary_entry ρ hρ x z).mul
        (continuous_unitary_entry ρ hρ y w).star))
  have hoff {a c : Fin n} (hac : a ≠ c) (b f : Fin n) :
      ∫ g, (ρ g).val a b * star ((ρ g).val c f) ∂μ = 0 := by
    obtain ⟨g, hg⟩ := hdiag a
    apply integral_eq_zero_of_mul_left_eq_neg (μ := μ) (g := g)
    intro x
    simp [map_mul, hg, Matrix.diagonal_mul, Ne.symm hac]
  have hswap_integral (a c b f : Fin n) :
      (∫ g, (ρ g).val a b * star ((ρ g).val a f) ∂μ) =
        ∫ g, (ρ g).val c b * star ((ρ g).val c f) ∂μ := by
    obtain ⟨g, hg⟩ := hswap a c
    rw [← integral_mul_left_eq_self (μ := μ)
      (fun x ↦ (ρ x).val a b * star ((ρ x).val a f)) g]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul, Matrix.UnitaryGroup.mul_val, hg]
    have hb : ((Equiv.swap a c).permMatrix ℂ * (ρ x).val) a b = (ρ x).val c b := by
      rw [PEquiv.toMatrix_mul_apply]
      simp
    have hf : ((Equiv.swap a c).permMatrix ℂ * (ρ x).val) a f = (ρ x).val c f := by
      rw [PEquiv.toMatrix_mul_apply]
      simp
    rw [hb, hf]
  by_cases hac : a = c
  · subst c
    by_cases hbf : b = f
    · subst f
      simpa using haar_unitary_second_moment μ hn ρ hρ hdiag hswap a a b
    · have hsum : (n : ℂ) * ∫ g, (ρ g).val a b * star ((ρ g).val a f) ∂μ = 0 := by
        calc
          _ = ∑ _x : Fin n, ∫ g, (ρ g).val a b * star ((ρ g).val a f) ∂μ := by simp
          _ = ∑ x : Fin n, ∫ g, (ρ g).val x b * star ((ρ g).val x f) ∂μ := by
            exact Finset.sum_congr rfl fun x _ ↦ hswap_integral a x b f
          _ = ∫ g, ∑ x : Fin n, (ρ g).val x b * star ((ρ g).val x f) ∂μ := by
            rw [integral_finsetSum]
            exact fun x _ ↦ hint x x b f
          _ = ∫ _g : G, (0 : ℂ) ∂μ := by
            apply integral_congr_ae
            filter_upwards with g
            have hu := Matrix.UnitaryGroup.star_mul_self (ρ g)
            have hfb := congrFun (congrFun hu f) b
            simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
              mul_comm, hbf, Ne.symm hbf] using hfb
          _ = 0 := by simp
      have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      rw [ite_eq_right (by simp [hbf])]
      apply mul_left_cancel₀ hn'
      rw [hsum, mul_zero]
  · rw [ite_eq_right (by simp [hac])]
    exact hoff hac b f

/-- The matrix-unit expansion of a unitary in a matrix star algebra. -/
theorem matrixStarBlockUnitary_expansion {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (u : unitary B) :
    (matrixSubalgebraUnitary B u).val =
      ∑ j, ∑ k, ∑ l, (matrixStarBlockUnitaryRepresentation B Q j u).val k l •
        B.subtype (matrixStarBlockUnit B Q j k l) := by
  have he : u.val = ∑ j, ∑ k, ∑ l, Q.equiv u.val j k l • matrixStarBlockUnit B Q j k l :=
    (Q.equiv.symm_apply_apply u.val).symm.trans
      (matrixAlgebraicBlocks_symm_expansion B Q.toAlgebraic (Q.equiv u.val))
  change u.val.val = _
  calc
    _ = B.subtype (∑ j, ∑ k, ∑ l,
        Q.equiv u.val j k l • matrixStarBlockUnit B Q j k l) := congrArg B.subtype he
    _ = ∑ j, B.subtype (∑ k, ∑ l,
        Q.equiv u.val j k l • matrixStarBlockUnit B Q j k l) := by rw [map_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_smul]
      rfl

@[simp] theorem matrixStarBlockLiftUnitary_apply_other {d : ℕ}
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B) {j j' : Fin Q.count}
    (h : j' ≠ j) (U : Matrix.unitaryGroup (Fin (Q.size j)) ℂ) :
    matrixStarBlockUnitaryRepresentation B Q j' (matrixStarBlockLiftUnitary B Q j U) = 1 := by
  apply Subtype.ext
  simp [matrixStarBlockUnitaryRepresentation, matrixStarBlockLiftUnitary, h]

/-- Second moments indexed by the matrix units of all simple summands. -/
theorem matrixStarBlock_haar_second_moment {d : ℕ} (B : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B)
    [MeasurableSpace (unitary B)] [MeasurableMul (unitary B)] [OpensMeasurableSpace (unitary B)]
    [CompactSpace (unitary B)] (μ : Measure (unitary B))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (x y : Σ j, Fin (Q.size j) × Fin (Q.size j)) :
    ∫ u, (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2 *
        star ((matrixStarBlockUnitaryRepresentation B Q y.1 u).val y.2.1 y.2.2) ∂μ =
      if x = y then (Q.size x.1 : ℂ)⁻¹ else 0 := by
  let (j : Fin Q.count) : Nonempty (Fin (Q.size j)) := Fin.pos_iff_nonempty.mp (Q.size_pos j)
  rcases x with ⟨j, k, l⟩
  rcases y with ⟨j', k', l'⟩
  by_cases hj : j = j'
  · subst j'
    have hs := matrixStarBlockUnitaryRepresentation_has_symmetries B Q j
    simpa using haar_unitary_second_moment_general μ (Q.size_pos j)
      (matrixStarBlockUnitaryRepresentation B Q j)
      (continuous_matrixStarBlockUnitaryRepresentation B Q j) hs.1 hs.2 k k' l l'
  · rw [ite_eq_right (by simp [hj])]
    let g := matrixStarBlockLiftUnitary B Q j (matrixSignUnitary k)
    apply integral_eq_zero_of_mul_left_eq_neg (μ := μ) (g := g)
    intro u
    have hsame := matrixStarBlockLiftUnitary_apply B Q j (matrixSignUnitary k)
    have hother := matrixStarBlockLiftUnitary_apply_other B Q (j := j) (j' := j') (Ne.symm hj)
      (matrixSignUnitary k)
    simp only [map_mul]
    rw [hsame, hother]
    simp [matrixSignUnitary, Matrix.diagonal_mul]

/-- Haar energy of an arbitrary matrix-unit expansion. -/
theorem matrixStarBlock_haar_matrixUnit_energy {d : ℕ} [NeZero d]
    (B : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B)
    [MeasurableSpace (unitary B)] [MeasurableMul (unitary B)] [OpensMeasurableSpace (unitary B)]
    [CompactSpace (unitary B)] (μ : Measure (unitary B))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (E : (Σ j, Fin (Q.size j) × Fin (Q.size j)) → CMatrix d) :
    ∫ u, hsNorm (∑ x, (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2 •
        E x) ^ 2 ∂μ =
      ∑ j, (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l, hsNorm (E ⟨j, k, l⟩) ^ 2 := by
  classical
  let (j : Fin Q.count) : Nonempty (Fin (Q.size j)) := Fin.pos_iff_nonempty.mp (Q.size_pos j)
  let c : unitary B → (Σ j, Fin (Q.size j) × Fin (Q.size j)) → ℂ := fun u x ↦
    (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2
  let V : (Σ j, Fin (Q.size j) × Fin (Q.size j)) → FiniteMatrixHilbert d := fun x ↦
    finiteMatrixHilbertEquiv d (E x)
  have hc (x) : Continuous (fun u ↦ c u x) :=
    continuous_unitary_entry (matrixStarBlockUnitaryRepresentation B Q x.1)
      (continuous_matrixStarBlockUnitaryRepresentation B Q x.1) x.2.1 x.2.2
  have hmoment (x y) : ∫ u, c u x * star (c u y) ∂μ =
      if x = y then (Q.size x.1 : ℂ)⁻¹ else 0 :=
    matrixStarBlock_haar_second_moment B Q μ x y
  have hint (x y) : Integrable
      (fun u ↦ (c u x * star (c u y)) * inner ℂ (V y) (V x)) μ :=
    integrable_continuous_of_compactGroup (((hc x).mul (hc y).star).mul continuous_const)
  have hcomplex :
      (∫ u, inner ℂ (∑ x, c u x • V x) (∑ x, c u x • V x) ∂μ) =
        ∑ x, (Q.size x.1 : ℂ)⁻¹ * inner ℂ (V x) (V x) := by
    calc
      _ = ∫ u, ∑ x, ∑ y, (c u x * star (c u y)) * inner ℂ (V y) (V x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with u
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum,
          mul_assoc, RCLike.star_def]
      _ = ∑ x, ∑ y, ∫ u, (c u x * star (c u y)) * inner ℂ (V y) (V x) ∂μ := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro x _
          rw [integral_finsetSum]
          exact fun y _ ↦ hint x y
        · exact fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y
      _ = _ := by
        simp_rw [integral_mul_const, hmoment]
        simp
  have hrepr (u) : (∑ x, c u x • V x) =
      finiteMatrixHilbertEquiv d (∑ x, c u x • E x) := by
    simp only [V, map_sum, map_smul]
  apply Complex.ofReal_injective
  calc
    ((∫ u, hsNorm (∑ x, (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2 •
        E x) ^ 2 ∂μ : ℝ) : ℂ) =
        ∫ u, inner ℂ (∑ x, c u x • V x) (∑ x, c u x • V x) ∂μ := by
      change ((∫ u, hsNorm (∑ x, c u x • E x) ^ 2 ∂μ : ℝ) : ℂ) = _
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards with u
      rw [hrepr, inner_self_eq_norm_sq_to_K, finiteMatrixHilbert_norm, Complex.ofReal_pow]
      rfl
    _ = _ := hcomplex
    _ = _ := by
      simp only [inner_self_eq_norm_sq_to_K, V, finiteMatrixHilbert_norm]
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_pow, Fintype.sum_sigma, Fintype.sum_prod_type,
        Finset.mul_sum]
      rfl

/-- The Haar average of the squared energy of the trace projection. -/
theorem matrixStarBlock_haar_projection_energy {d : ℕ} [NeZero d]
    (B A : StarSubalgebra ℂ (CMatrix d)) (Q : MatrixSubalgebraStarBlocks B)
    [MeasurableSpace (unitary B)] [MeasurableMul (unitary B)] [OpensMeasurableSpace (unitary B)]
    [CompactSpace (unitary B)] (μ : Measure (unitary B))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    ∫ u, hsNorm (matrixTraceProjection A (matrixSubalgebraUnitary B u).val) ^ 2 ∂μ =
      ∑ j, (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l,
        hsNorm (matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q j k l))) ^ 2 := by
  classical
  let E : (Σ j, Fin (Q.size j) × Fin (Q.size j)) → CMatrix d := fun x ↦
    matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q x.1 x.2.1 x.2.2))
  have hu (u) : matrixTraceProjection A (matrixSubalgebraUnitary B u).val =
      ∑ x, (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2 • E x := by
    calc
      _ = matrixTraceProjection A (∑ j, ∑ k, ∑ l,
          (matrixStarBlockUnitaryRepresentation B Q j u).val k l •
            B.subtype (matrixStarBlockUnit B Q j k l)) := by
        rw [matrixStarBlockUnitary_expansion]
      _ = ∑ j, ∑ k, ∑ l, (matrixStarBlockUnitaryRepresentation B Q j u).val k l •
          matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q j k l)) := by
        simp only [map_sum, map_smul]
      _ = _ := by
        simp only [E, Fintype.sum_sigma, Fintype.sum_prod_type]
  calc
    _ = ∫ u, hsNorm (∑ x, (matrixStarBlockUnitaryRepresentation B Q x.1 u).val x.2.1 x.2.2 •
        E x) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with u
      rw [hu]
    _ = _ := matrixStarBlock_haar_matrixUnit_energy B Q μ E

/-- The Haar defect is one minus the normalized sum of the projected matrix-unit energies. -/
theorem haarDefect_eq {d : ℕ} [NeZero d] (B A : StarSubalgebra ℂ (CMatrix d))
    (Q : MatrixSubalgebraStarBlocks B) (μ : @Measure (unitary B) (borel _))
    [@IsProbabilityMeasure (unitary B) (borel _) μ]
    [@Measure.IsMulLeftInvariant (unitary B) (borel _) _ μ] :
    haarDefect B A μ = 1 - ∑ j, (Q.size j : ℝ)⁻¹ * ∑ k, ∑ l,
      hsNorm (matrixTraceProjection A (B.subtype (matrixStarBlockUnit B Q j k l))) ^ 2 := by
  let : MeasurableSpace (unitary B) := borel _
  let : BorelSpace (unitary B) := ⟨rfl⟩
  let : CompactSpace (unitary B) := isCompact_iff_compactSpace.mp
    (isCompact_unitary_of_finiteDimensional (R := B))
  let : MeasurableMul (unitary B) :=
    ⟨fun _ ↦ (continuous_const.mul continuous_id).measurable,
      fun _ ↦ (continuous_id.mul continuous_const).measurable⟩
  have henergy := matrixStarBlock_haar_projection_energy B A Q μ
  have hval : Continuous (fun u : unitary B ↦ (matrixSubalgebraUnitary B u).val) := by
    change Continuous (fun u : unitary B ↦ u.val.val)
    exact continuous_subtype_val.comp continuous_subtype_val
  have hproj : Continuous
      (fun u : unitary B ↦ matrixTraceProjection A (matrixSubalgebraUnitary B u).val) :=
    (matrixTraceProjection A).continuous_of_finiteDimensional.comp hval
  have hhs : Continuous
      (fun u : unitary B ↦ hsNorm (matrixTraceProjection A (matrixSubalgebraUnitary B u).val)) := by
    simp_rw [← finiteMatrixHilbert_norm]
    exact ((finiteMatrixHilbertEquiv d).toLinearMap.continuous_of_finiteDimensional.comp hproj).norm
  have hint : Integrable
      (fun u : unitary B ↦
        hsNorm (matrixTraceProjection A (matrixSubalgebraUnitary B u).val) ^ 2) μ :=
    (hhs.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold haarDefect
  simp_rw [matrixTraceProjection_unitary_pythagoras]
  rw [integral_sub (integrable_const 1) hint, henergy]
  simp

end PolyCounterexample.Blueprint
