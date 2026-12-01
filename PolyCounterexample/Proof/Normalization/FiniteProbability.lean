module

public import PolyCounterexample.Spec.MarkovPartition
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.FiniteProbability

open scoped BigOperators ComplexConjugate
variable {n : ℕ} (μ : FiniteProbability n)

/-- Embed functions into Euclidean space using the square roots of the probability masses. -/
def embedding : (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun f := WithLp.toLp 2 (fun i => (Real.sqrt (μ.mass i) : ℂ) * f i)
  map_add' f g := by apply PiLp.ext; intro i; simp [mul_add]
  map_smul' c f := by apply PiLp.ext; intro i; simp [mul_left_comm]

theorem embedding_norm_sq (f : Fin n → ℂ) : ‖μ.embedding f‖^2 = μ.normSq f := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt (μ.mass i) : ℂ) * f i‖^2 = μ.mass i * ‖f i‖^2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (μ.mass_pos i).le]

theorem embedding_norm (f : Fin n → ℂ) : ‖μ.embedding f‖ = μ.norm f := by
  rw [norm, ← embedding_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem normSq_nonneg (f : Fin n → ℂ) : 0 ≤ μ.normSq f :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (μ.mass_pos i).le (sq_nonneg _))

theorem norm_nonneg (f : Fin n → ℂ) : 0 ≤ μ.norm f := Real.sqrt_nonneg _

theorem norm_sq (f : Fin n → ℂ) : (μ.norm f)^2 = μ.normSq f := Real.sq_sqrt (μ.normSq_nonneg f)

theorem norm_add_le (f g : Fin n → ℂ) : μ.norm (f + g) ≤ μ.norm f + μ.norm g := by
  simp only [← embedding_norm, map_add]
  exact _root_.norm_add_le _ _

theorem norm_neg (f : Fin n → ℂ) : μ.norm (-f) = μ.norm f := by
  rw [← embedding_norm, ← embedding_norm, map_neg, _root_.norm_neg]

theorem norm_smul (c : ℂ) (f : Fin n → ℂ) : μ.norm (c • f) = ‖c‖ * μ.norm f := by
  rw [← embedding_norm, ← embedding_norm, map_smul, _root_.norm_smul]

theorem norm_le_one (f : Fin n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) : μ.norm f ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  calc
    μ.normSq f ≤ ∑ i, μ.mass i * 1 := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (by nlinarith [_root_.norm_nonneg (f i), hf i]) (μ.mass_pos i).le)
    _ = 1^2 := by simp [μ.total]

theorem embedding_pairing (f g : Fin n → ℂ) : inner ℂ (μ.embedding f) (μ.embedding g) = μ.pairing f g := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℂ ((Real.sqrt (μ.mass i) : ℂ) * f i) ((Real.sqrt (μ.mass i) : ℂ) * g i) = _
  rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hs : (Real.sqrt (μ.mass i) : ℂ)^2 = (μ.mass i : ℂ) := by
    exact_mod_cast Real.sq_sqrt (μ.mass_pos i).le
  calc
    _ = (Real.sqrt (μ.mass i) : ℂ)^2 * conj (f i) * g i := by ring
    _ = _ := by rw [hs]

theorem setMass_nonneg (S : Finset (Fin n)) : 0 ≤ μ.setMass S :=
  Finset.sum_nonneg (fun i _ => (μ.mass_pos i).le)

theorem setMass_pos {S : Finset (Fin n)} (hS : S.Nonempty) : 0 < μ.setMass S :=
  Finset.sum_pos (fun i _ => μ.mass_pos i) hS

theorem setMass_univ : μ.setMass Finset.univ = 1 := μ.total

theorem setMass_empty : μ.setMass ∅ = 0 := by simp [setMass]

theorem setMass_mono {S T : Finset (Fin n)} (h : S ⊆ T) : μ.setMass S ≤ μ.setMass T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (μ.mass_pos i).le)

theorem setMass_le_one (S : Finset (Fin n)) : μ.setMass S ≤ 1 :=
  (μ.setMass_mono (Finset.subset_univ _)).trans_eq μ.setMass_univ

theorem setMass_biUnion (G : Finset (Finset (Fin n)))
    (hG : (G : Set (Finset (Fin n))).Pairwise Disjoint) :
    μ.setMass (G.biUnion id) = ∑ S ∈ G, μ.setMass S := by
  classical
  exact Finset.sum_biUnion hG

/-- The complex-valued indicator function of a finite set. -/
def indicator (_μ : FiniteProbability n) (S : Finset (Fin n)) (i : Fin n) : ℂ := if i ∈ S then 1 else 0

theorem indicator_norm_le_one (S : Finset (Fin n)) (i : Fin n) : ‖μ.indicator S i‖ ≤ 1 := by
  simp only [indicator]
  split_ifs <;> norm_num

theorem indicator_normSq (S : Finset (Fin n)) : μ.normSq (μ.indicator S) = μ.setMass S := by
  classical
  simp [normSq, indicator, setMass, apply_ite, Finset.sum_ite_mem]

theorem indicator_norm (S : Finset (Fin n)) : μ.norm (μ.indicator S) = Real.sqrt (μ.setMass S) := by
  rw [norm, μ.indicator_normSq]

theorem pairing_self (f : Fin n → ℂ) : (μ.pairing f f).re = μ.normSq f := by
  rw [← μ.embedding_pairing, ← μ.embedding_norm_sq]
  simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (μ.embedding f)

theorem pairing_re_le (f g : Fin n → ℂ) : (μ.pairing f g).re ≤ μ.norm f * μ.norm g := by
  rw [← μ.embedding_pairing, ← μ.embedding_norm, ← μ.embedding_norm]
  exact re_inner_le_norm (𝕜 := ℂ) (μ.embedding f) (μ.embedding g)

theorem pairing_sub_right (f g h : Fin n → ℂ) :
    μ.pairing f (g - h) = μ.pairing f g - μ.pairing f h := by
  simp only [← μ.embedding_pairing, map_sub, inner_sub_right]

theorem pairing_sub_left (f g h : Fin n → ℂ) :
    μ.pairing (f - g) h = μ.pairing f h - μ.pairing g h := by
  simp only [← μ.embedding_pairing, map_sub, inner_sub_left]

theorem normSq_sub (f g : Fin n → ℂ) :
    μ.normSq (f - g) = μ.normSq f + μ.normSq g - 2 * (μ.pairing f g).re := by
  rw [← μ.embedding_norm_sq, map_sub, norm_sub_sq (𝕜 := ℂ)]
  change ‖μ.embedding f‖^2 - 2 * (inner ℂ (μ.embedding f) (μ.embedding g)).re +
    ‖μ.embedding g‖^2 = _
  rw [μ.embedding_pairing, μ.embedding_norm_sq, μ.embedding_norm_sq]
  ring

theorem partition_class_mass_pos (s : Setoid (Fin n)) (i : Fin n) :
    0 < μ.setMass (partitionClass s i) := by
  classical
  exact μ.setMass_pos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, s.refl i⟩⟩

end PolyCounterexample.FiniteProbability
