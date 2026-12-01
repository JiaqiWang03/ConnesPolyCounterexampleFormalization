module

public import PolyCounterexample.Proof.Quartic.DefectTransfer
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

/-- The explicit graph in the proof of A.4: every vertex is within two edges
of one of the seven penalized vertices. All edge memberships are kernel checks. -/
theorem graph_defects_at_most_three (δ : Symbol → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hseed : ∀ u, u ∈ penalizedSymbols ∨ u = D.sz → δ u ≤ B)
    (hstep : ∀ u v, (u,v) ∈ balanceEdges ∨ (v,u) ∈ balanceEdges → δ u ≤ δ v+B) :
    ∀ u, δ u ≤ 3*B := by
  have hCd := hseed D.Cd (Or.inl (by decide))
  have hCp := hseed D.Cp (Or.inl (by decide))
  have hr := hseed D.r (Or.inl (by decide))
  have hCa := hseed D.Ca (Or.inl (by decide))
  have hv := hseed D.v (Or.inl (by decide))
  have hell := hseed D.ell (Or.inl (by decide))
  have hsz := hseed D.sz (Or.inr rfl)
  have hx : δ D.x ≤ 2*B := by
    have h := hstep D.x D.Cd (Or.inr (by decide))
    linarith
  have ha : δ D.a ≤ 2*B := by
    have h := hstep D.a D.r (Or.inr (by decide))
    linarith
  have hq : δ D.q ≤ 2*B := by
    have h := hstep D.q D.r (Or.inr (by decide))
    linarith
  intro u
  fin_cases u
  · change δ D.x ≤ _; linarith
  · change δ D.z ≤ _
    have h := hstep D.z D.r (Or.inr (by decide)); linarith
  · change δ D.z2 ≤ _
    have h := hstep D.z2 D.r (Or.inl (by decide)); linarith
  · change δ D.z3 ≤ _
    have h := hstep D.z3 D.r (Or.inr (by decide)); linarith
  · change δ D.a ≤ _; linarith
  · change δ D.b ≤ _
    have h := hstep D.b D.a (Or.inr (by decide)); linarith
  · change δ D.aPlus ≤ _
    have h := hstep D.aPlus D.r (Or.inl (by decide)); linarith
  · change δ D.d ≤ _
    have h := hstep D.d D.Cp (Or.inr (by decide)); linarith
  · change δ D.e2 ≤ _
    have h := hstep D.e2 D.ell (Or.inl (by decide)); linarith
  · change δ D.p ≤ _
    have h := hstep D.p D.a (Or.inl (by decide)); linarith
  · change δ D.Cd ≤ _; linarith
  · change δ D.Cp ≤ _; linarith
  · change δ D.t ≤ _
    have h := hstep D.t D.r (Or.inl (by decide)); linarith
  · change δ D.r ≤ _; linarith
  · change δ D.Ca ≤ _; linarith
  · change δ D.q ≤ _; linarith
  · change δ D.v ≤ _; linarith
  · change δ D.ell ≤ _; linarith
  · change δ D.s ≤ _
    have h := hstep D.s D.x (Or.inr (by decide)); linarith
  · change δ D.sz ≤ _; linarith
  · change δ D.W ≤ _
    have h := hstep D.W D.a (Or.inl (by decide)); linarith
  · change δ D.j ≤ _
    have h := hstep D.j D.q (Or.inl (by decide)); linarith

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]
variable (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)

include hxs in
theorem dictionary_gram_bound_three (u : Symbol) :
    gramDefect (evalGaussian xs (dictionary u)) ≤ 3*Real.sqrt (2*quarticRho xs) := by
  apply graph_defects_at_most_three (fun u => gramDefect (evalGaussian xs (dictionary u)))
    (Real.sqrt (2*quarticRho xs)) (Real.sqrt_nonneg _)
  · intro v hv
    rcases hv with hv | rfl
    · exact penalizedUnitary_bound xs hxs v hv
    · exact selectorUnitary_bound xs hxs
  · intro a b hab
    rcases hab with hab | hab
    · exact (edgeDefect_bound xs hxs a b hab).1
    · exact (edgeDefect_bound xs hxs b a hab).2

include hxs in
/-- The uniform raw unitarity bound of Lemma A.4 with its original constant 5. -/
theorem dictionary_gram_bound (u : Symbol) :
    gramDefect (evalGaussian xs (dictionary u)) ≤ 5*Real.sqrt (quarticRho xs) := by
  have hc : 3*Real.sqrt 2 ≤ (5 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg 2]
  calc
    _ ≤ 3*Real.sqrt (2*quarticRho xs) := dictionary_gram_bound_three xs hxs u
    _ = (3*Real.sqrt 2)*Real.sqrt (quarticRho xs) := by rw [Real.sqrt_mul (by norm_num)]; ring
    _ ≤ 5*Real.sqrt (quarticRho xs) := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)

end PolyCounterexample.Quartic
