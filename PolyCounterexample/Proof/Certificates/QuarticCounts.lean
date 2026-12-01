module

public import PolyCounterexample.Proof.Certificates.QuarticExpansion
public import PolyCounterexample.Proof.Certificates.QuarticSupport
public import PolyCounterexample.Proof.Certificates.QuarticSupportData
public import PolyCounterexample.Proof.Quartic.Polynomial
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

local instance countsWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Sparse data for the scaled sum underlying `flatPolynomial m`. -/
def flatData (m : ℤ) : Raw :=
  (1,((367*m-1 : ℤ) : GaussianInt)) ::
    (baseData.tail ++ q14Data.tail.map (fun wc => (wc.1,(m : GaussianInt)*wc.2)))

theorem flatData_keys (m : ℤ) : (flatData m).map Prod.fst = flatWords := by
  simp [flatData,flatWords,List.map_map,Function.comp_def]

theorem flatData_nonzero (m : ℤ) (hm : 0 < m) : ∀ wc ∈ flatData m, wc.2 ≠ 0 := by
  intro wc hw
  simp only [flatData,List.mem_cons,List.mem_append,List.mem_map] at hw
  rcases hw with rfl | hb | ⟨vc,hv,rfl⟩
  · change ((367*m-1 : ℤ) : GaussianInt) ≠ 0
    exact Int.cast_ne_zero.mpr (by omega)
  · exact base_tail_nonzero wc hb
  · exact mul_ne_zero (Int.cast_ne_zero.mpr (ne_of_gt hm)) (q14_tail_nonzero vc hv)

/-- The scaled sparse data denotes the corresponding flattened polynomial. -/
theorem flatData_sound (m : ℤ) : denote (flatData m) = flatPolynomial m := by
  have hb : denote baseData = MonoidAlgebra.single 1 (-1) + denote baseData.tail := rfl
  have hq : denote q14Data = MonoidAlgebra.single 1 367 + denote q14Data.tail := rfl
  have hc : MonoidAlgebra.single (1 : MultiWord 37) ((367*m-1 : ℤ) : GaussianInt) =
      MonoidAlgebra.single 1 (-1) + m • MonoidAlgebra.single 1 367 := by
    rw [MonoidAlgebra.smul_single,← MonoidAlgebra.single_add]
    congr 1
    simp only [zsmul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat]
    ring
  unfold flatPolynomial
  rw [← base_expansion,← q14_expansion,hb,hq]
  simp only [flatData,denote_cons,denote_append,denote_scale_map,hc,smul_add]
  abel

/-- For positive scaling, the flattened polynomial has exactly the certified support words. -/
theorem flatPolynomial_support (m : ℤ) (hm : 0 < m) :
    (flatPolynomial m).coeff.support = flatWords.toFinset := by
  rw [← flatData_sound,denote_support _ (by rw [flatData_keys]; exact flatWords_nodup)
    (flatData_nonzero m hm),flatData_keys]
  rfl

theorem flatPolynomial_count (m : ℤ) (hm : 0 < m) : (flatPolynomial m).coeff.support.card = 914 := by
  rw [flatPolynomial_support m hm,List.toFinset_card_of_nodup flatWords_nodup,flatWords_length]

theorem flatPolynomial_degree (m : ℤ) (hm : 0 < m) :
    (flatPolynomial m).coeff.support.sup (fun w => w.toList.length) = 4 := by
  rw [flatPolynomial_support m hm]
  exact flatWords_degree

/-- The flattened polynomial has exactly 914 supporting words. -/
theorem fFlat_count : fFlat.coeff.support.card = 914 := flatPolynomial_count _ quarticScale_positive

/-- Every supporting word of the flattened polynomial has maximum degree four. -/
theorem fFlat_degree : fFlat.coeff.support.sup (fun w => w.toList.length) = 4 :=
  flatPolynomial_degree _ quarticScale_positive

end PolyCounterexample.Quartic.Certificate
