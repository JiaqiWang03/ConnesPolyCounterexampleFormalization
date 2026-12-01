module

public import PolyCounterexample.Proof.Algebra.InvolutionReduction

@[expose] public section
namespace PolyCounterexample.Checked

/-- Evaluating the signal at involutions recovers the distinguished word `omega`. -/
theorem signal_readout {A : Type*} [Monoid A] (xs : Fin 6 → A)
    (hsq : ∀ i, xs i * xs i = 1) :
    FreeMonoid.lift xs Readout.signal = FreeMonoid.lift xs omega :=
  eval_signal xs hsq

/-- Each retained relator is a conjugate of its penalty after evaluation. -/
theorem retained_readout {A : Type*} [Monoid A] [StarMul A]
    (xs : Fin 6 → A) (hsq : ∀ i, xs i * xs i = 1)
    (hsa : ∀ i, star (xs i) = xs i) (i : Fin 15) :
    ∃ c : Word, FreeMonoid.lift xs (retainedRelator i) =
      FreeMonoid.lift xs c * FreeMonoid.lift xs (retainedPenalty i) *
        star (FreeMonoid.lift xs c) :=
  ⟨penaltyConjugator (retainedRelator i), eval_retained_conjugate xs hsq hsa i⟩

end PolyCounterexample.Checked
