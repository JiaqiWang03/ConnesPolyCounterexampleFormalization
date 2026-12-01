module

public import PolyCounterexample.Proof.Algebra.CubicReduction
public import PolyCounterexample.Proof.Algebra.GramPolynomial
public import PolyCounterexample.Proof.Algebra.ScalarMatrixPositivity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample

/-- Proposition A.9. The cubic trace-zero argument, real quadratic reduction,
homogenization and real Gram factorization are all supplied by proved lemmas. -/
theorem degree_three_minimality (n : ℕ) : DegreeThreeMinimality n := by
  intro p hsa hd hpos
  let r := p-multiHomogeneous 3 p
  have hc : multiHomogeneous 3 p ∈ multiCyclicSpan n := cubic_part_cyclic p hsa hd (hpos 3)
  have hrsa : star r = r := by
    dsimp only [r]
    rw [star_sub,hsa,← multiHomogeneous_star,hsa]
  have hrd : MultiDegreeLE r 2 := cubic_remainder_degree p hd
  have hreal := quadratic_realPart_difference r hrsa hrd
  have hq : p-realPartPolynomial r ∈ multiCyclicSpan n := by
    have he : p-realPartPolynomial r = multiHomogeneous 3 p+(r-realPartPolynomial r) := by
      dsimp only [r]
      abel
    rw [he]
    exact add_mem hc hreal
  let G := quadraticGram r
  have hG : G.PosSemidef := by
    apply affine_gram_posSemidef G (quadraticGram_symmetric r hrsa)
    intro x
    have hscalar := scalar_nonnegative_of_matrix p (hpos 1) x
    have he : multiEval (fun i => (x i:ℂ)) p = (gramValue G (affineCoordinates x):ℂ) := by
      calc
        _ = multiEval (fun i => (x i:ℂ)) (realPartPolynomial r) :=
          scalar_eval_cyclic_equivalent _ hq
        _ = multiEval (fun i => (x i:ℂ)) (gramPolynomial G) := by rw [quadraticGram_represents r hrd]
        _ = _ := gramPolynomial_scalar G x
    rw [he] at hscalar
    exact hscalar
  obtain ⟨B,hB⟩ := positive_gram_factorization G hG
  have hsum : p-(∑ k : Option (Fin n), (realAffinePolynomial (B k none) (fun i => B k (some i)))^2)
      ∈ multiCyclicSpan n := by
    rw [← gramPolynomial_factor B,hB,quadraticGram_represents r hrd]
    exact hq
  let e := Fintype.equivFin (Option (Fin n))
  refine ⟨Fintype.card (Option (Fin n)),fun j => B (e.symm j) none,
    fun j i => B (e.symm j) (some i), ?_⟩
  have he : (∑ j : Fin (Fintype.card (Option (Fin n))),
      (realAffinePolynomial (B (e.symm j) none) (fun i => B (e.symm j) (some i)))^2) =
      ∑ k : Option (Fin n), (realAffinePolynomial (B k none) (fun i => B k (some i)))^2 :=
    e.symm.sum_comp (fun k => (realAffinePolynomial (B k none) (fun i => B k (some i)))^2)
  rw [he]
  exact hsum

end PolyCounterexample
