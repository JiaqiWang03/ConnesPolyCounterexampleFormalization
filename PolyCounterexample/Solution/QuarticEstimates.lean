module

public import PolyCounterexample.Proof.Quartic.FourFactorPerturbation

@[expose] public section
namespace PolyCounterexample.Checked

/-- The product-majorant identity for pairs of finite matrices. -/
theorem quartic_majorant : Quartic.MajorantIdentity :=
  fun _ _ => Quartic.product_majorant_identity

/-- The four-factor perturbation bound for the quartic construction. -/
theorem four_factor_perturbation : Quartic.FourFactorEstimate :=
  fun _ _ => Quartic.four_factor_perturbation

end PolyCounterexample.Checked
