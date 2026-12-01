module

public import PolyCounterexample.Proof.Quartic.EnergyBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

open ThomGame.Analysis
variable {d : ℕ} [NeZero d]

/-- The normalized Hilbert--Schmidt size of the Gram defect of a matrix. -/
def gramDefect (A : CMatrix d) : ℝ := hsNorm (1-star A*A)

theorem gramDefect_star (A : CMatrix d) : gramDefect (star A) = gramDefect A := by
  have hL := hsNorm_sub_sq (1 : CMatrix d) (star A*A)
  have hR := hsNorm_sub_sq (1 : CMatrix d) (A*star A)
  simp only [star_one,one_mul] at hL hR
  rw [hsNorm_mul_star_eq_star_mul,normalizedTrace_mul_comm A (star A)] at hR
  unfold gramDefect
  rw [star_star]
  nlinarith [hsNorm_nonneg (1-A*star A),hsNorm_nonneg (1-star A*A)]

theorem gramDefect_transfer (A B : CMatrix d) :
    gramDefect A ≤ gramDefect B+hsNorm (star A*A-B*star B) := by
  have ht := hsNorm_add_le (1-B*star B) (B*star B-star A*A)
  have he : (1-B*star B)+(B*star B-star A*A) = 1-star A*A := by abel
  rw [he,hsNorm_sub_comm (B*star B) (star A*A)] at ht
  have hb : hsNorm (1-B*star B) = gramDefect B := by
    simpa only [gramDefect,star_star] using gramDefect_star B
  rw [hb] at ht
  exact ht

theorem gramDefect_transfer_reverse (A B : CMatrix d) :
    gramDefect B ≤ gramDefect A+hsNorm (star A*A-B*star B) := by
  simpa only [gramDefect_star,star_star,hsNorm_sub_comm] using gramDefect_transfer (star B) (star A)

variable (xs : Fin 37 → CMatrix d) (hxs : ∀ j, star (xs j) = xs j)

include hxs in
theorem matrixLetter_gramDefect (l : Letter) :
    gramDefect (matrixLetter xs l) = gramDefect (evalGaussian xs (dictionary l.1)) := by
  unfold matrixLetter letterPolynomial
  split
  · rw [evalGaussian_star xs hxs,gramDefect_star]
  · rfl

def productEdges : ShortWord → List (Symbol × Symbol)
  | .one _ => []
  | .two a b => [(a.1,b.1)]

def balanceEdges : List (Symbol × Symbol) :=
  quadraticEquations.flatMap (fun LR => productEdges LR.1 ++ productEdges LR.2)

theorem productEdges_source {w : ShortWord} {u v : Symbol} (h : (u,v) ∈ productEdges w) :
    ∃ a b : Letter, w = ShortWord.two a b ∧ a.1 = u ∧ b.1 = v := by
  cases w with
  | one a => simp [productEdges] at h
  | two a b =>
    simp only [productEdges,List.mem_singleton,Prod.mk.injEq] at h
    exact ⟨a,b,rfl,h.1.symm,h.2.symm⟩

include hxs in
theorem edgeDefect_bound (u v : Symbol) (huv : (u,v) ∈ balanceEdges) :
    gramDefect (evalGaussian xs (dictionary u)) ≤
      gramDefect (evalGaussian xs (dictionary v))+Real.sqrt (2*quarticRho xs) ∧
    gramDefect (evalGaussian xs (dictionary v)) ≤
      gramDefect (evalGaussian xs (dictionary u))+Real.sqrt (2*quarticRho xs) := by
  obtain ⟨LR,hLR,he⟩ := List.mem_flatMap.mp huv
  rcases List.mem_append.mp he with he | he
  all_goals
    obtain ⟨a,b,hw,ha,hb⟩ := productEdges_source he
    have hbal : hsNorm (star (matrixLetter xs a)*matrixLetter xs a-matrixLetter xs b*star (matrixLetter xs b)) ≤
        Real.sqrt (2*quarticRho xs) := by
      apply rawBalance_bound xs hxs a b
      exact ⟨LR,hLR,by simp [hw]⟩
    have h1 := gramDefect_transfer (matrixLetter xs a) (matrixLetter xs b)
    have h2 := gramDefect_transfer_reverse (matrixLetter xs a) (matrixLetter xs b)
    rw [matrixLetter_gramDefect xs hxs,matrixLetter_gramDefect xs hxs,ha,hb] at h1 h2
    constructor <;> linarith

end PolyCounterexample.Quartic
