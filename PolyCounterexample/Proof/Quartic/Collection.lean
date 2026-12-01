module

public import PolyCounterexample.Proof.Certificates.QuarticCollectionData
public import PolyCounterexample.Proof.Certificates.QuarticExpansion
public import PolyCounterexample.Proof.Certificates.QuarticSupport
public import PolyCounterexample.Proof.Quartic.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic

open Certificate
local instance collectedProofWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

theorem collected_expansion (m : ℤ) : collectedPolynomial m =
    denote collectedBaseData + m • denote collectedQ14Data := by
  rw [collectedPolynomial,q14_raw_checked,base_raw_checked,q14_collection_checked,base_collection_checked]

theorem collectedPolynomial_hermitian (m : ℤ) : star (collectedPolynomial m) = collectedPolynomial m := by
  have hb : star (denote collectedBaseData) = denote collectedBaseData := by
    rw [← adj_sound,collectedBase_adjoint_checked]
  have hq : star (denote collectedQ14Data) = denote collectedQ14Data := by
    rw [← adj_sound,collectedQ14_adjoint_checked]
  simp only [collected_expansion,star_add,star_zsmul,hb,hq]

theorem collectedPolynomial_cyclic (m : ℤ) : CyclicEquivalent (flatPolynomial m) (collectedPolynomial m) := by
  have hb := same_cyclicRaw baseData collectedBaseData base_cyclic_checked
  have hq := same_cyclicRaw q14Data collectedQ14Data q14_cyclic_checked
  change _ ∈ cyclicSpan at hb hq ⊢
  rw [flatPolynomial,← base_expansion,← q14_expansion,collected_expansion]
  have he : denote baseData + m • denote q14Data -
      (denote collectedBaseData + m • denote collectedQ14Data) =
      (denote baseData-denote collectedBaseData) + m • (denote q14Data-denote collectedQ14Data) := by
    module
  rw [he]
  exact cyclicSpan.add_mem hb (cyclicSpan.toAddSubgroup.zsmul_mem hq m)

/-- A raw certificate whose denotation is the scaled collected polynomial. -/
def collectedData (m : ℤ) : Raw :=
  (1,((367*m-1 : ℤ) : GaussianInt)) ::
    (collectedBaseData.tail ++ collectedQ14Data.tail.map (fun wc => (wc.1,(m : GaussianInt)*wc.2)))

theorem collectedData_keys (m : ℤ) : (collectedData m).map Prod.fst = collectedWords := by
  simp [collectedData,collectedWords,List.map_map,Function.comp_def]

theorem collectedData_nonzero (m : ℤ) (hm : 0 < m) : ∀ wc ∈ collectedData m, wc.2 ≠ 0 := by
  intro wc hw
  simp only [collectedData,List.mem_cons,List.mem_append,List.mem_map] at hw
  rcases hw with rfl | hb | ⟨vc,hv,rfl⟩
  · change ((367*m-1 : ℤ) : GaussianInt) ≠ 0
    exact Int.cast_ne_zero.mpr (by omega)
  · exact collectedBase_tail_nonzero wc hb
  · exact mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hm)) (collectedQ14_tail_nonzero vc hv)

theorem collectedData_sound (m : ℤ) : denote (collectedData m) = collectedPolynomial m := by
  have hb : denote collectedBaseData = MonoidAlgebra.single 1 (-1) + denote collectedBaseData.tail := rfl
  have hq : denote collectedQ14Data = MonoidAlgebra.single 1 367 + denote collectedQ14Data.tail := rfl
  have hc : MonoidAlgebra.single (1 : MultiWord 37) ((367*m-1 : ℤ) : GaussianInt) =
      MonoidAlgebra.single 1 (-1) + m • MonoidAlgebra.single 1 367 := by
    rw [MonoidAlgebra.smul_single,← MonoidAlgebra.single_add]
    congr 1
    simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    ring
  rw [collected_expansion,hb,hq]
  simp only [collectedData,denote_cons,denote_append,denote_scale_map,hc,smul_add]
  abel

theorem collectedPolynomial_support (m : ℤ) (hm : 0 < m) :
    (collectedPolynomial m).coeff.support = collectedWords.toFinset := by
  rw [← collectedData_sound,denote_support _ (by rw [collectedData_keys]; exact collectedWords_nodup)
    (collectedData_nonzero m hm),collectedData_keys]
  rfl

theorem collectedPolynomial_count (m : ℤ) (hm : 0 < m) :
    (collectedPolynomial m).coeff.support.card = 387 := by
  rw [collectedPolynomial_support m hm,List.toFinset_card_of_nodup collectedWords_nodup,collectedWords_length]

theorem collectedPolynomial_degree (m : ℤ) (hm : 0 < m) :
    (collectedPolynomial m).coeff.support.sup (fun w => w.toList.length) = 4 := by
  rw [collectedPolynomial_support m hm]
  exact collectedWords_degree

theorem fFour_hermitian : star fFour = fFour := collectedPolynomial_hermitian _

theorem fFour_cyclic : CyclicEquivalent fFlat fFour := collectedPolynomial_cyclic _

theorem fFour_count : fFour.coeff.support.card = 387 := collectedPolynomial_count _ quarticScale_positive

theorem fFour_degree : fFour.coeff.support.sup (fun w => w.toList.length) = 4 :=
  collectedPolynomial_degree _ quarticScale_positive

end PolyCounterexample.Quartic
