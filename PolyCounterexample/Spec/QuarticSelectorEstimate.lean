module

public import PolyCounterexample.Spec.TracialFunctional
public import PolyCounterexample.Spec.QuarticSelector

@[expose] public noncomputable section
namespace PolyCounterexample.Quartic

universe u

/-- Lemma A.2 for every normalized positive tracial star algebra, in
particular every finite tracial von Neumann algebra. -/
def QuarticSelectorEstimate : Prop := ∀ (A : Type u) [Ring A] [StarRing A]
  [Algebra ℂ A] [StarModule ℂ A] (τ : NormalizedTracialFunctional A) (g s : A),
  star g*g = 1 → g*star g = 1 → star s = s → s^2 = 1 →
  traceTwoNorm τ (g^5-1)^2 ≤ traceTwoNorm τ (unitarySelector g s)^2+
    (5/2 : ℝ)*traceTwoNorm τ (unitarySelector g s)

end PolyCounterexample.Quartic
