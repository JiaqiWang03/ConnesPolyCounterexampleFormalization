module

public import PolyCounterexample.Spec.FiniteSignRounding
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.OperatorRounding

/-- Construct the finite sign-rounding operator package from spectral signs and trace-norm estimates. -/
theorem finite_sign_rounding (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : FiniteSignRounding H := by
  intro M τ N m X w hX hnorm hcover
  dsimp only
  let q := finiteRoundingPenalty τ X w
  let S := fun j => algebraSign M (X j) (hX j)
  have hpen (k : Fin m) : 0 ≤ finiteWordPenalty τ (finiteEvalWord X (w k)) :=
    finiteWordPenalty_nonneg τ (finiteEvalWord_contraction X hnorm (w k))
  have hq : 0 ≤ q := Finset.sum_nonneg (fun k _ => hpen k)
  have hle (k : Fin m) : finiteWordPenalty τ (finiteEvalWord X (w k)) ≤ q :=
    Finset.single_le_sum (fun j _ => hpen j) (Finset.mem_univ k)
  have hs (j : Fin N) : star (S j) = S j := algebraSign_star M (X j) (hX j)
  have hss (j : Fin N) : S j*S j = 1 := algebraSign_sq M (X j) (hX j)
  have hpolar (j : Fin N) : S j*X j = CFC.abs (X j) := algebraSign_mul M (X j) (hX j)
  have hsign (j : Fin N) : traceTwoNorm τ (X j-S j) ≤ Real.sqrt (q/2) := by
    obtain ⟨k,hk⟩ := hcover j
    exact Real.le_sqrt_of_sq_le ((finite_member_sign_error τ X S (fun j => (hX j).star_eq)
      hs hss hpolar hnorm (w k) j hk).trans (div_le_div_of_nonneg_right (hle k) (by norm_num)))
  have hres (k : Fin m) : traceTwoNorm τ (1-finiteEvalWord X (w k)) ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le ((finite_residual_bound τ (finiteEvalWord_contraction X hnorm (w k))).trans (hle k))
  refine ⟨hq,fun j => ⟨hs j,hss j⟩,hsign,hres,?_⟩
  intro L hL k
  have hp := finiteEvalWord_perturb τ X S hnorm (fun j => symmetry_norm_le (hs j) (hss j)) hsign (w k)
  have hp' : traceTwoNorm τ (finiteEvalWord X (w k)-finiteEvalWord S (w k)) ≤
      L*Real.sqrt (q/2) := hp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hL k)) (Real.sqrt_nonneg _))
  have ht := traceTwoNorm_add τ (1-finiteEvalWord X (w k))
    (finiteEvalWord X (w k)-finiteEvalWord S (w k))
  have he : (1-finiteEvalWord X (w k))+(finiteEvalWord X (w k)-finiteEvalWord S (w k)) =
      1-finiteEvalWord S (w k) := by abel
  rw [he] at ht
  calc
    _ ≤ Real.sqrt q+L*Real.sqrt (q/2) := ht.trans (add_le_add (hres k) hp')
    _ = _ := by rw [Real.sqrt_div hq 2]; ring

end PolyCounterexample.OperatorRounding
