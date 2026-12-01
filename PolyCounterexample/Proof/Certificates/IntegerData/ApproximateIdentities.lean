module

public import PolyCounterexample.Proof.Certificates.ApproximateWords
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckNodes
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckProducts
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckPositions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Certificate.IntegerData

open IntegerRelations ThomGame.Word

/-- The derivation-depth bound for the distance between a basis product and its residual root. -/
theorem basis_product_error_depth {G : Type*} [Group G]
    (L : InvariantLength G) (xs : Fin 6 → G) (ε : ℝ)
    (hrel : ∀ i, L.value (eval xs (relator i)) ≤ ε) (i j : Fin 121) :
    L.dist ((eval xs (basis.get i.val))⁻¹ * eval xs (basis.get j.val))
      (eval xs (roots.get (productClasses.get (i.val * 121 + j.val)))) ≤
      ((nodes.get (productNodes.get (i.val * 121 + j.val))).depth : ℝ) * ε := by
  let k := i.val * 121 + j.val
  have hk : k < 14641 := by dsimp [k]; omega
  have hc := productsChecked k hk
  simp only [checkProduct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hnode⟩, hword⟩, hroot⟩ := hc
  have hnodes : ∀ n, n < nodes.size → checkNode rules roots nodes n = true := by
    intro n hn
    apply nodesChecked
    change n < 19355 at hn
    exact hn
  have h := forest_error L xs ε hrel rules roots nodes hnodes (productNodes.get k) hnode
  have heval : (eval xs (basis.get i.val))⁻¹ * eval xs (basis.get j.val) =
      eval xs (nodes.get (productNodes.get k)).word := by
    have hdiv : k / 121 = i.val := by dsimp [k]; omega
    have hmod : k % 121 = j.val := by dsimp [k]; omega
    change FreeGroup.reduce (inverse (basis.get (k / 121)) ++ basis.get (k % 121)) = _ at hword
    rw [hdiv, hmod] at hword
    rw [← eval_inverse, ← eval_append, ← eval_reduce, hword]
  change L.dist _ (eval xs (roots.get (productClasses.get k))) ≤ _
  rw [heval, ← hroot]
  exact h

theorem matrix_basis_product_error_depth {d : ℕ}
    (U : Fin 6 → ThomGame.Analysis.UnitaryMatrix d) (ε : ℝ)
    (hrel : ∀ i, ThomGame.Analysis.unitaryLength (eval U (relator i)) ≤ ε) (i j : Fin 121) :
    ThomGame.Analysis.unitaryDist
      ((eval U (basis.get i.val))⁻¹ * eval U (basis.get j.val))
      (eval U (roots.get (productClasses.get (i.val * 121 + j.val)))) ≤
      ((nodes.get (productNodes.get (i.val * 121 + j.val))).depth : ℝ) * ε := by
  rw [ThomGame.Analysis.unitaryDist_eq_length]
  exact basis_product_error_depth (matrixInvariantLength d) U ε hrel i j

/-- Every basis product is within ten relator-error units of its residual root. -/
theorem basis_product_error {G : Type*} [Group G]
    (L : InvariantLength G) (xs : Fin 6 → G) (ε : ℝ) (hε : 0 ≤ ε)
    (hrel : ∀ i, L.value (eval xs (relator i)) ≤ ε) (i j : Fin 121) :
    L.dist ((eval xs (basis.get i.val))⁻¹ * eval xs (basis.get j.val))
      (eval xs (roots.get (productClasses.get (i.val * 121 + j.val)))) ≤ 10 * ε := by
  have h := basis_product_error_depth L xs ε hrel i j
  have hk : i.val * 121 + j.val < 14641 := by omega
  have hb := positionsChecked _ hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hd : ((nodes.get (productNodes.get (i.val * 121 + j.val))).depth : ℝ) ≤ 10 := by
    exact_mod_cast hb.2
  exact h.trans (mul_le_mul_of_nonneg_right hd hε)

theorem matrix_basis_product_error {d : ℕ}
    (U : Fin 6 → ThomGame.Analysis.UnitaryMatrix d) (ε : ℝ) (hε : 0 ≤ ε)
    (hrel : ∀ i, ThomGame.Analysis.unitaryLength (eval U (relator i)) ≤ ε) (i j : Fin 121) :
    ThomGame.Analysis.unitaryDist
      ((eval U (basis.get i.val))⁻¹ * eval U (basis.get j.val))
      (eval U (roots.get (productClasses.get (i.val * 121 + j.val)))) ≤ 10 * ε := by
  rw [ThomGame.Analysis.unitaryDist_eq_length]
  exact basis_product_error (matrixInvariantLength d) U ε hε hrel i j

end PolyCounterexample.Certificate.IntegerData
