module

public import PolyCounterexample.Proof.Normalization.MixingDual
public import PolyCounterexample.Proof.Normalization.MixingIteration
public import PolyCounterexample.Proof.Normalization.MixingOrientations

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

/-- Lemma `lem:onesidedmixing`, for both the forward tuple and its adjoint. -/
theorem blueprint_one_sided_mixing : Blueprint.OneSidedMixing := by
  apply oneSidedMixing_of_forward
  intro d m _ _ V lam r hlam hl1 hr hspec l n hl hn
  exact forward_mixing_of_pointwise_bounds V lam r hlam hl1 hr hspec l n hl hn
    (mixingDual_hsNorm V lam r hlam hl1 hr hspec l hl)
    (mixingDual_hsNorm_sq V lam r hlam hl1 hr hspec l hl)

end PolyCounterexample.Normalization
