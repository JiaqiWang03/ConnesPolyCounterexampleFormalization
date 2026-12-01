module

public import PolyCounterexample.Spec.QuarticStructure
public import PolyCounterexample.Proof.Certificates.QuarticCounts
public import PolyCounterexample.Proof.Quartic.Representative

@[expose] public section
namespace PolyCounterexample.Checked

/-- Hermitian symmetry, support and degree counts, and exact rules for the quartic pair. -/
theorem quartic_structure : Quartic.QuarticStructure :=
  ⟨Quartic.fFlat_hermitian, Quartic.fFour_hermitian,
    Quartic.Certificate.fFlat_count, Quartic.fFour_count,
    Quartic.Certificate.fFlat_degree, Quartic.fFour_degree,
    Quartic.fFour_cyclic, Quartic.fFour_exact_rule⟩

end PolyCounterexample.Checked
