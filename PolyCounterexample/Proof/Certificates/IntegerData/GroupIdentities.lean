module

public import PolyCounterexample.Proof.Certificates.IntegerData.CheckNodes
public import PolyCounterexample.Proof.Certificates.IntegerData.CheckProducts
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.Certificate.IntegerData

open IntegerRelations ThomGame.Word

/-- Every product class used by the Gram certificate is justified by a
checked derivation from (2.8), in any group satisfying those relations. -/
theorem basis_product_identity {G : Type*} [Group G] (xs : Fin 6 → G)
    (hrel : ∀ i, eval xs (relator i) = 1) (i j : Fin 121) :
    (eval xs (basis.get i.val))⁻¹ * eval xs (basis.get j.val) =
      eval xs (roots.get (productClasses.get (i.val * 121 + j.val))) := by
  have hidx : i.val * 121 + j.val < 14641 := by omega
  have hnodes : ∀ k, k < nodes.size → checkNode rules roots nodes k = true := by
    intro k hk
    apply nodesChecked
    change k < 19355 at hk
    exact hk
  have h := product_sound xs hrel rules roots basis nodes productNodes productClasses hnodes
    (i.val * 121 + j.val) (productsChecked _ hidx)
  change (eval xs (basis.get ((i.val * 121 + j.val) / 121)))⁻¹ *
    eval xs (basis.get ((i.val * 121 + j.val) % 121)) = _ at h
  have hd : (i.val * 121 + j.val) / 121 = i.val := by omega
  have hm : (i.val * 121 + j.val) % 121 = j.val := by omega
  simpa only [hd, hm] using h

end PolyCounterexample.Certificate.IntegerData
