module

public import PolyCounterexample.Spec.QuarticRepresentative
public import PolyCounterexample.Proof.Certificates.QuarticData
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Quartic.Certificate

local instance representativeProofWordDecidableEq : DecidableEq (MultiWord 37) := inferInstanceAs (DecidableEq (List (Fin 37)))

/-- Expand each word into its doubled representative and normalize the coefficients. -/
def doubledRaw (p : Raw) : Raw := normalize (p.flatMap (fun wc =>
  (doubledWordRaw wc.1).map (fun vd => (vd.1,wc.2*vd.2))))

theorem denote_gaussian_scale (c : GaussianInt) (p : Raw) :
    denote (p.map (fun wd => (wd.1,c*wd.2))) = c • denote p := by
  induction p with
  | nil => simp
  | cons wd ps ih =>
    obtain ⟨w,d⟩ := wd
    simp only [List.map_cons,denote_cons,ih,smul_add,MonoidAlgebra.smul_single,smul_eq_mul]

theorem doubledCollection_single (w : MultiWord 37) (c : GaussianInt) :
    doubledCollection (MonoidAlgebra.single w c) = c • denote (doubledWordRaw w) := by
  change Finsupp.linearCombination GaussianInt _ (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single]

/-- Doubling sparse data implements the doubled collection map on denotations. -/
theorem doubledRaw_sound (p : Raw) : denote (doubledRaw p) = doubledCollection (denote p) := by
  rw [doubledRaw,normalize_sound]
  induction p with
  | nil => simp
  | cons wc ps ih =>
    obtain ⟨w,c⟩ := wc
    simp only [List.flatMap_cons,denote_append,denote_gaussian_scale,ih,denote_cons,map_add,doubledCollection_single]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem q14_doubled_checked : doubledRaw q14Data = scale 2 collectedQ14Data := by decide +kernel

theorem base_doubled_checked : doubledRaw baseData = scale 2 collectedBaseData := by decide +kernel

end PolyCounterexample.Quartic.Certificate
