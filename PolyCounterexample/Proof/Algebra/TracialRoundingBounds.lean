module

public import PolyCounterexample.Proof.Algebra.TracialNorm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.OperatorRounding

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable (τ : NormalizedTracialFunctional A)

/-- The squared two-norm distance to the polar symmetry is bounded by the
trace of one minus the absolute value. -/
theorem sign_error_bound (a S : A) (ha : star a = a) (hs : star S = S)
    (hss : S*S = 1) (hpolar : S*a = CFC.abs a) (hnorm : ‖a‖ ≤ 1) :
    traceTwoNorm τ (a-S)^2 ≤ 1-(τ.trace (CFC.abs a)).re := by
  have hright : a*S = CFC.abs a := by
    have h := congrArg star hpolar
    simpa only [star_mul,ha,hs,(CFC.abs_nonneg a).isSelfAdjoint.star_eq] using h
  have hsq : CFC.abs a*CFC.abs a = a*a := by rw [CFC.abs_mul_abs,ha]
  have he : star (a-S)*(a-S) =
      (1-CFC.abs a)+(CFC.abs a*CFC.abs a-CFC.abs a) := by
    rw [star_sub,ha,hs,sub_mul,mul_sub,mul_sub,hright,hpolar,hss,hsq]
    abel
  have hn : ‖CFC.abs a‖ ≤ 1 := by rwa [CFC.norm_abs]
  have ho : star (a-S)*(a-S) ≤ 1-CFC.abs a := by
    rw [he]
    exact add_le_of_nonpos_right (sub_nonpos.mpr
      (CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one (CFC.abs_nonneg a) hn))
  have ht := trace_mono τ ho
  simpa only [traceTwoNorm_sq,map_sub,τ.normalized,Complex.sub_re,Complex.one_re] using ht

/-- Evaluates a finite word at a tuple of algebra elements. -/
def finiteEvalWord {N : ℕ} (X : Fin N → A) (w : List (Fin N)) : A := (w.map X).prod

/-- The real trace penalty associated with a single word value. -/
def finiteWordPenalty (b : A) : ℝ := (τ.trace (2-b-star b)).re

/-- The total trace penalty over a finite family of words. -/
def finiteRoundingPenalty {N m : ℕ} (X : Fin N → A) (w : Fin m → List (Fin N)) : ℝ :=
  ∑ k, finiteWordPenalty τ (finiteEvalWord X (w k))

/-- Unfolds the finite word penalty as the stated real trace expression. -/
theorem finiteWordPenalty_eq (b : A) : finiteWordPenalty τ b = 2-2*(τ.trace b).re := by
  have htwo : τ.trace (2:A) = 2 := by
    have h := trace_nat_mul τ 2 (1:A)
    simpa only [mul_one,τ.normalized,Nat.cast_ofNat] using h
  simp only [finiteWordPenalty,map_sub,τ.hermitian,htwo,Complex.sub_re,Complex.star_def,Complex.conj_re]
  norm_num
  ring

/-- Every contraction has nonnegative finite word penalty. -/
theorem finiteWordPenalty_nonneg {b : A} (hb : ‖b‖ ≤ 1) : 0 ≤ finiteWordPenalty τ b := by
  rw [finiteWordPenalty_eq]
  linarith [(trace_real_le_twoNorm τ b).trans (traceTwoNorm_contraction τ b hb)]

/-- The finite residual is bounded by the corresponding rounding expression. -/
theorem finite_residual_bound {b : A} (hb : ‖b‖ ≤ 1) :
    traceTwoNorm τ (1-b)^2 ≤ finiteWordPenalty τ b := by
  have hp := trace_mono τ (contraction_star_mul hb)
  have he : star (1-b)*(1-b) = 1-b-star b+star b*b := by
    simp only [star_sub,star_one]
    noncomm_ring
  rw [traceTwoNorm_sq,he,finiteWordPenalty_eq]
  simp only [map_add,map_sub,τ.normalized,τ.hermitian,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.star_def,Complex.conj_re] at hp ⊢
  linarith

/-- Evaluation of a finite word at contractions is a contraction. -/
theorem finiteEvalWord_contraction {N : ℕ} (X : Fin N → A) (hX : ∀ j, ‖X j‖ ≤ 1)
    (w : List (Fin N)) : ‖finiteEvalWord X w‖ ≤ 1 := by
  nontriviality A
  induction w with
  | nil => simp [finiteEvalWord]
  | cons j w ih =>
    change ‖X j*finiteEvalWord X w‖ ≤ 1
    exact (norm_mul_le _ _).trans ((mul_le_mul (hX j) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- Perturbing each letter bounds the perturbation of a finite word evaluation. -/
theorem finiteEvalWord_perturb {N : ℕ} (X Y : Fin N → A)
    (hX : ∀ j, ‖X j‖ ≤ 1) (hY : ∀ j, ‖Y j‖ ≤ 1)
    {η : ℝ} (hdist : ∀ j, traceTwoNorm τ (X j-Y j) ≤ η) (w : List (Fin N)) :
    traceTwoNorm τ (finiteEvalWord X w-finiteEvalWord Y w) ≤ w.length*η := by
  induction w with
  | nil => simp [finiteEvalWord,traceTwoNorm_zero]
  | cons j w ih =>
    have he : finiteEvalWord X (j::w)-finiteEvalWord Y (j::w) =
        (X j-Y j)*finiteEvalWord X w+Y j*(finiteEvalWord X w-finiteEvalWord Y w) := by
      change X j*finiteEvalWord X w-Y j*finiteEvalWord Y w = _
      noncomm_ring
    rw [he]
    have h1 := (traceTwoNorm_mul_right τ (X j-Y j) (finiteEvalWord X w)
      (finiteEvalWord_contraction X hX w)).trans (hdist j)
    have h2 := (traceTwoNorm_mul_left τ (Y j) (finiteEvalWord X w-finiteEvalWord Y w) (hY j)).trans ih
    have ht := traceTwoNorm_add τ ((X j-Y j)*finiteEvalWord X w)
      (Y j*(finiteEvalWord X w-finiteEvalWord Y w))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

/-- The sign error for each finite word is bounded by its rounding penalty. -/
theorem finite_member_sign_error {N : ℕ} (X S : Fin N → A)
    (hX : ∀ j, star (X j) = X j) (hS : ∀ j, star (S j) = S j)
    (hSS : ∀ j, S j*S j = 1) (hpolar : ∀ j, S j*X j = CFC.abs (X j))
    (hnorm : ∀ j, ‖X j‖ ≤ 1) (w : List (Fin N)) (j : Fin N) (hj : j ∈ w) :
    traceTwoNorm τ (X j-S j)^2 ≤ finiteWordPenalty τ (finiteEvalWord X w)/2 := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hj
  have he : τ.trace (finiteEvalWord X (u++j::v)) =
      τ.trace (X j*(finiteEvalWord X v*finiteEvalWord X u)) := by
    simp only [finiteEvalWord,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    rw [τ.tracial,mul_assoc]
  have hn : ‖finiteEvalWord X v*finiteEvalWord X u‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (finiteEvalWord_contraction X hnorm v)
      (finiteEvalWord_contraction X hnorm u) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have ht := trace_real_polar_bound τ (X j) (S j) _ (hS j) (hSS j) (hpolar j) hn
  have hs := sign_error_bound τ (X j) (S j) (hX j) (hS j) (hSS j) (hpolar j) (hnorm j)
  rw [finiteWordPenalty_eq,he]
  linarith

end PolyCounterexample.OperatorRounding
