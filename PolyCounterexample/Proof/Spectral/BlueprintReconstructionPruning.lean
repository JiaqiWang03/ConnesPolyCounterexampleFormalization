module

public import ThomGame.Analysis.MatrixALTFiniteReconstruction

@[expose] public section
namespace PolyCounterexample.Spectral

open ThomGame.Analysis
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
variable {d : Nat} [NeZero d]

/-- Select the retained block projection and separate its rectangular
eigenvalues into the two spectral bands. -/
theorem blueprint_exists_matrixALT_retained_projection {μ : Type*} [Fintype μ] [DecidableEq μ]
    (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (hpair : ∀ A B, normalizedTrace (star (F A) * B) = normalizedTrace (star A * F B))
    (E : μ → CMatrix d) (hE : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hsum : ∑ i, E i = 1)
    (hbimod : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (rho : ℝ) (hrho : 0 < rho) (hsmall : rho ≤ 1 / 2)
    (hsigma : matrixScalarMixingError E F.toLinearMap ≤ rho ^ 4)
    (hdelta : matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ^ 2 ≤ rho ^ 7) :
    ∃ S : Finset μ, ∃ p : CMatrix d,
      p = matrixRetainedBlockProjection E S ∧ p = ∑ i ∈ Finset.univ \ S, E i ∧ IsStarProjection p ∧
      (normalizedTrace (1 - p)).re ≤ 64 * rho ∧
      ∀ i ∉ S, ∀ j ∉ S, ∀ (lam : ℝ) (X : CMatrix d), X ≠ 0 → E i * X = X → X * E j = X →
        F X = (lam : ℂ) • X → (-rho ≤ lam ∧ lam ≤ rho) ∨ (1 - rho ≤ lam ∧ lam ≤ 1) := by
  obtain ⟨S, ht, hbands⟩ := exists_matrixALT_retained_eigenvalue_bands F hF htrace hpair E hE hne horth
    hbimod rho hrho hsmall hsigma
  refine ⟨S, matrixRetainedBlockProjection E S, rfl, matrixRetainedBlockProjection_sum E S hsum,
    matrixRetainedBlockProjection_isStarProjection E S hE horth, ?_, hbands⟩
  rw [matrixRetainedBlockProjection_trace]
  apply ht.trans
  apply (div_le_iff₀ (pow_pos hrho 6)).mpr
  calc
    _ ≤ 64 * rho ^ 7 := mul_le_mul_of_nonneg_left hdelta (by norm_num)
    _ = _ := by ring

/-- Prune the retained blocks and construct their compatible matrix units
with trace-loss and approximation bounds. -/
theorem blueprint_exists_matrixALT_pruned_matrix_units {μ : Type*} [Fintype μ] [DecidableEq μ]
    (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y))
    (E : μ → CMatrix d) (hE : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hsum : ∑ i, E i = 1)
    (hbimod : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (rho : ℝ) (hrho : 0 < rho) (hsmall : rho ≤ 1 / 1024)
    (hsigma : matrixScalarMixingError E F.toLinearMap ≤ rho ^ 4)
    (hdelta : matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ^ 2 ≤ rho ^ 7) :
    ∃ S : Finset μ, ∃ (o : S → S) (q : S → CMatrix d) (W : S → S → CMatrix d),
      IsStarProjection (∑ i : S, E i.val) ∧
      (normalizedTrace (1 - ∑ i : S, E i.val)).re ≤ 64 * rho ∧
      (∀ i ∈ S, ∀ j ∈ S, ∀ (lam : ℝ) (X : CMatrix d),
        X ≠ 0 → E i * X = X → X * E j = X → F X = (lam : ℂ) • X →
        (-rho ≤ lam ∧ lam ≤ rho) ∨ (1 - rho ≤ lam ∧ lam ≤ 1)) ∧
      IsStarProjection (∑ i, q i) ∧ (∑ i, q i) ≤ (∑ i : S, E i.val) ∧
      (normalizedTrace (1 - ∑ i, q i)).re ≤ 64 * rho + 2 * rho ∧
      (∀ i j, matrixRectangleHasHighEigenvalue F.toLinearMap (E i.val) (E j.val) rho ↔ o i = o j) ∧
      (∀ i j, o i = o j → (E (o i).val).rank ≤ (E j.val).rank) ∧
      (∀ i, o (o i) = o i) ∧ (∀ i, q (o i) = E (o i).val) ∧
      (∀ i, IsStarProjection (q i) ∧ q i ≤ E i.val ∧ (q i).rank = (E (o i).val).rank ∧
        (normalizedTrace (q i)).re = (normalizedTrace (E (o i).val)).re ∧
        (1 - 2 * rho) * (normalizedTrace (E i.val)).re ≤ (normalizedTrace (q i)).re) ∧
      (∀ i, W i i = q i) ∧ (∀ i j, star (W i j) = W j i) ∧
      (∀ i j, E i.val * W i j = W i j ∧ W i j * E j.val = W i j) ∧
      (∀ i j, W i j ≠ 0 ↔ o i = o j) ∧
      (∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0) ∧
      (∀ i j, o i = o j → hsNorm (W i j) ^ 2 = (normalizedTrace (q i)).re ∧
        matrixOpNorm (W i j) ≤ 1 ∧
        hsNorm (F (W i j) - W i j) ^ 2 ≤ 288 * rho * (normalizedTrace (q i)).re) := by
  obtain ⟨B, p, _, hpsum, hp, hpmass, hbands⟩ := blueprint_exists_matrixALT_retained_projection
    F hF htrace hpair E hE hne horth hsum hbimod rho hrho (by linarith) hsigma hdelta
  let S := Finset.univ \ B
  have hb : ∀ a ∈ S, ∀ b ∈ S, ∀ (lam : ℝ) (X : CMatrix d),
      X ≠ 0 → E a * X = X → X * E b = X → F X = (lam : ℂ) • X →
      (-rho ≤ lam ∧ lam ≤ rho) ∨ (1 - rho ≤ lam ∧ lam ≤ 1) := by
    intro a ha b hb
    exact hbands a (Finset.mem_sdiff.mp ha).2 b (Finset.mem_sdiff.mp hb).2
  obtain ⟨o, q, W, hiff, hmin, hid, hdiag, hq, hWdiag, hstar, hsupport, hneW, hmul, herror⟩ :=
    exists_matrixALT_class_matrix_units F hF htrace hpair E hE hne horth hbimod
      rho hrho.le hsmall hsigma S hb
  have hpS : p = ∑ i : S, E i.val := by
    rw [Finset.sum_coe_sort]
    exact hpsum
  have horthS : Pairwise (fun i j : S => E i.val * E j.val = 0) := by
    intro i j hij
    exact horth (fun h => hij (Subtype.ext h))
  obtain ⟨hqsum, hle, hloss⟩ := matrixSubprojection_sum_trace_loss (fun i : S => E i.val) q
    (fun i => hE i.val) (fun i => (hq i).1) horthS (fun i => (hq i).2.1)
      (2 * rho) (by positivity) (fun i => (hq i).2.2.2.2)
  rw [hpS] at hp hpmass
  exact ⟨S, o, q, W, hp, hpmass, hb, hqsum, hle, hloss.trans (add_le_add hpmass le_rfl),
    hiff, hmin, hid, hdiag, hq, hWdiag, hstar, hsupport, hneW, hmul, herror⟩

/-- Complete the pruned matrix units to a coordinate algebra and identify
its conditional expectation rectangle by rectangle. -/
theorem blueprint_exists_matrixALT_coordinate_algebra {μ : Type*} [Fintype μ] [DecidableEq μ]
    (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y))
    (E : μ → CMatrix d) (hE : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hsum : ∑ i, E i = 1)
    (hbimod : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (rho : ℝ) (hrho : 0 < rho) (hsmall : rho ≤ 1 / 1024)
    (hsigma : matrixScalarMixingError E F.toLinearMap ≤ rho ^ 4)
    (hdelta : matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ^ 2 ≤ rho ^ 7) :
    ∃ S : Finset μ, ∃ (o : S → S) (W : S → S → CMatrix d) (A : StarSubalgebra ℂ (CMatrix d)),
      IsStarProjection (∑ i : S, E i.val) ∧
      (normalizedTrace (1 - ∑ i : S, E i.val)).re ≤ 64 * rho ∧
      IsStarProjection (∑ i, W i i) ∧ (∑ i, W i i) ≤ (∑ i : S, E i.val) ∧
      (normalizedTrace (1 - ∑ i, W i i)).re ≤ 64 * rho + 2 * rho ∧
      (∀ i, IsStarProjection (W i i) ∧ W i i ≤ E i.val ∧
        (1 - 2 * rho) * (normalizedTrace (E i.val)).re ≤ (normalizedTrace (W i i)).re) ∧
      (∀ i j, star (W i j) = W j i) ∧
      (∀ i j, E i.val * W i j = W i j ∧ W i j * E j.val = W i j) ∧
      (∀ i j, W i j ≠ 0 ↔ o i = o j) ∧
      (∀ i j k l, o i = o j → W i j * W k l = if j = k then W i l else 0) ∧
      (∀ i j, W i j ∈ A) ∧
      matrixPartitionScalarAlgebra E ≤ A ∧
      (∀ X, X ∈ A ↔ ∃ Y ∈ matrixUnitSpan W, ∃ Z : CMatrix d,
        ((1 - ∑ i, W i i) * Z = Z ∧ Z * (1 - ∑ i, W i i) = Z) ∧ Y + Z = X) ∧
      (∀ X, matrixTraceProjection A X = matrixSubmoduleTraceProjection (matrixUnitSpan W) X +
        (1 - ∑ i, W i i) * X * (1 - ∑ i, W i i)) ∧
      (∀ i j (hl : E i.val * W i j = W i j) (hr : W i j * E j.val = W i j),
        ‖matrixScalarBimoduleRectangleMap F.toLinearMap E hbimod i.val j.val -
          matrixRectangleLineProjection (E i.val) (E j.val) (W i j) hl hr‖ ≤ 113 * Real.sqrt rho) := by
  obtain ⟨S, o, q, W, hp, hpmass, hbands, hQ, hQp, hQmass, hiff, _, _, _,
    hq, hdiag, hstar, hsupport, hneW, hmul, herr⟩ :=
    blueprint_exists_matrixALT_pruned_matrix_units F hF htrace hpair E hE hne horth hsum hbimod
      rho hrho hsmall hsigma hdelta
  have hzero i j (hij : o i ≠ o j) : W i j = 0 := by
    by_contra h
    exact hij ((hneW i j).mp h)
  let A := matrixUnitCompletionAlgebra o W hzero hmul hstar
  have hsumq : (∑ i, W i i) = ∑ i, q i := Finset.sum_congr rfl (fun i _ => hdiag i)
  refine ⟨S, o, W, A, hp, hpmass, hsumq.symm ▸ hQ, hsumq.symm ▸ hQp,
    hsumq.symm ▸ hQmass, ?_, hstar, hsupport, hneW, hmul, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hdiag i]
    exact ⟨(hq i).1, (hq i).2.1, (hq i).2.2.2.2⟩
  · exact matrixUnitCompletionAlgebra_unit_mem o W hzero hmul hstar
  · exact matrixPartitionScalarAlgebra_le_unitCompletion E hE horth S o W hzero hmul hstar hsupport
  · exact mem_matrixUnitCompletionAlgebra_iff o W hzero hmul hstar
  · exact matrixUnitCompletionAlgebra_expectation o W hzero hmul hstar
  · intro i j hl hr
    have hfix : hsNorm (F (W i j) - W i j) ^ 2 ≤ 288 * rho * hsNorm (W i j) ^ 2 := by
      by_cases hij : o i = o j
      · rw [(herr i j hij).1]
        exact (herr i j hij).2.2
      · rw [hzero i j hij, map_zero, sub_zero, hsNorm_zero]
        norm_num
    exact matrixUCP_unit_or_zero_projection_bound F hF htrace hpair E hE hne i.val j.val
      (matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra E) F.toLinearMap hbimod
        (E i.val) (E j.val) (matrixPartitionScalarAlgebra_projection_mem E i.val)
          (matrixPartitionScalarAlgebra_projection_mem E j.val))
      rho hrho.le hsmall hsigma (hbands i.val i.property j.val j.property)
        (W i j) hl hr ((hneW i j).trans (hiff i j).symm) hfix

/-- Approximate a nearly idempotent unital completely positive map by the
trace projection onto the reconstructed coordinate algebra. -/
theorem blueprint_exists_matrixALT_approximating_algebra {d : Nat} [NeZero d]
    {μ : Type*} [Fintype μ] [DecidableEq μ]
    (F : CMatrix d →CP CMatrix d) (hF : F 1 = 1)
    (htrace : ∀ X, normalizedTrace (F X) = normalizedTrace X)
    (hpair : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y))
    (E : μ → CMatrix d) (hE : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (horth : Pairwise (fun i j => E i * E j = 0)) (hsum : ∑ i, E i = 1)
    (hbimod : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (rho : ℝ) (hrho : 0 < rho) (hsmall : rho ≤ 1 / 1024)
    (hsigma : matrixScalarMixingError E F.toLinearMap ≤ rho ^ 4)
    (hdelta : matrixMixedNorm (F.toLinearMap.comp F.toLinearMap - F.toLinearMap) ^ 2 ≤ rho ^ 7) :
    ∃ A : StarSubalgebra ℂ (CMatrix d), matrixPartitionScalarAlgebra E ≤ A ∧
      matrixMixedNorm (F.toLinearMap - matrixTraceProjection A) ≤ 134 * Real.sqrt rho := by
  obtain ⟨S, _, W, A, _, hpmass, hQ, _, hQmass, _, _, hsupport, _, _, _, hD, _, hexpect, hbound⟩ :=
    blueprint_exists_matrixALT_coordinate_algebra F hF htrace hpair E hE hne horth hsum hbimod
      rho hrho hsmall hsigma hdelta
  have hinv (i j : S) : ∀ X ∈ matrixRectangleSubmodule (E i.val) (E j.val),
      F.toLinearMap X ∈ matrixRectangleSubmodule (E i.val) (E j.val) :=
    matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra E) F.toLinearMap hbimod
      (E i.val) (E j.val) (matrixPartitionScalarAlgebra_projection_mem E i.val)
        (matrixPartitionScalarAlgebra_projection_mem E j.val)
  have horthS : Pairwise (fun i j : S => E i.val * E j.val = 0) := by
    intro i j hij
    exact horth (fun he => hij (Subtype.ext he))
  have hb := matrixUnitSpan_completed_expectation_bound F.toLinearMap (matrixUCP_hsNorm_le F hF htrace)
    (fun i : S => E i.val) W (fun i => hE i.val) horthS hsupport hinv (113 * Real.sqrt rho)
    (by positivity) (fun i j => hbound i j (hsupport i j).1 (hsupport i j).2)
    (∑ i, W i i) hQ A hexpect
  exact ⟨A, hD, hb.trans (by
    have hp : Real.sqrt (2 * (normalizedTrace (1 - ∑ i : S, E i.val)).re) ≤ 12 * Real.sqrt rho := by
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hrho.le]; linarith
    have hq : Real.sqrt ((normalizedTrace (1 - ∑ i, W i i)).re) ≤ 9 * Real.sqrt rho := by
      apply Real.sqrt_le_iff.mpr; refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hrho.le]; linarith
    linarith)⟩

end PolyCounterexample.Spectral
