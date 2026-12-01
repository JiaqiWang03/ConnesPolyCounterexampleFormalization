module

public import PolyCounterexample.Proof.Certificates.ShortWitness.Representative
public import PolyCounterexample.Proof.Certificates.ShortWitness.SquaresSemantics

@[expose] public section
namespace PolyCounterexample.Blueprint

open ShortWitness

set_option maxRecDepth 1000000

/-- The explicit short integer certificate, with its exact non-representative budget. -/
theorem shortIntegerCertificate_of_residual
    (hResidual : certificateResidual weight factor = rawResidualRing) : ShortIntegerCertificate := by
  refine ⟨weight, factor, weights_positive, representative, ?_, ?_⟩
  · intro u hu
    rw [hResidual] at hu ⊢
    obtain ⟨t, ht, rfl⟩ := rawOriginal_of_mem_support hu
    obtain ⟨c, hc, s, hs, hword, _hcoefficient, hrep⟩ := rawOriginal_representativeRaw t ht
    have hrepresentative : representative (certificateImage t.1.toGroup) =
        c.representative.toGroup := by
      simp [representative, ← rawMatrixWord_eq, hrep]
    have himage : certificateImage c.representative.toGroup = certificateImage t.1.toGroup := by
      apply matrixCode_injective
      rw [← rawMatrixWord_eq, ← rawMatrixWord_eq]
      calc
        rawMatrixWord c.representative = c.matrix := rawResidual_representative_image hc
        _ = rawMatrixWord s.word := (rawResidual_image_of_mem hc hs).symm
        _ = rawMatrixWord t.1 := congrArg rawMatrixWord hword
    dsimp only
    rw [hrepresentative]
    refine ⟨rawResidual_representative_support hc, himage, ?_, ?_⟩
    · rw [← himage]
      exact rawResidual_class_sum hc
    · refine ⟨s.path.map RawRelatorFactor.semantics, ?_, ?_⟩
      · simpa using (rawResidual_class_path hc hs).1
      · simpa [RawResidualClass.pathSemantics, Function.comp_def, hword] using
        (rawResidual_class_path hc hs).2
  · rw [hResidual]
    exact rawResidual_budget_sum

end PolyCounterexample.Blueprint
