module

public import PolyCounterexample.Spec.SectionFourCertificate
public import PolyCounterexample.Proof.Certificates.ApproximateWords
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Blueprint

open Certificate

/-- `eq:Karea`, for any certified factorization. In particular this applies to the
unitaries of every finite tracial algebra equipped with its invariant 2-length. -/
theorem short_area_bound {G : Type*} [Group G] (L : InvariantLength G)
    (V : Fin 6 → G) {ε : ℝ} (hε : 0 ≤ ε)
    (hrel : ∀ i, L.value (ThomGame.Word.eval V (IntegerRelations.relator i)) ≤ ε)
    (u v : CertificateWord) (l : List RelatorFactor) (hl : l.length ≤ 13)
    (hword : (l.map RelatorFactor.word).prod = v⁻¹ * u) :
    L.value (FreeGroup.lift V (v⁻¹ * u)) ≤ 13 * ε := by
  let f := FreeGroup.lift V
  have hfactor (s : RelatorFactor) : L.value (f s.word) ≤ ε := by
    simp only [RelatorFactor.word, map_mul, map_inv, L.conj]
    split
    · rw [map_inv, L.inv]
      exact hrel _
    · exact hrel _
  have hsum (p : List RelatorFactor) :
      L.value (f (p.map RelatorFactor.word).prod) ≤ (p.length : ℝ) * ε := by
    induction p with
    | nil => simp [L.one]
    | cons s p ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.cast_add_one]
      exact (L.mul_le _ _).trans (by linarith [hfactor s])
  rw [← hword]
  exact (hsum l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hε)

end PolyCounterexample.Blueprint
