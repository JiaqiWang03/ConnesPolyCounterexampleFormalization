module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Data.ZMod.Basic

@[expose] public noncomputable section
namespace PolyCounterexample.GroupModel

/-- A concrete group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The nonidentity element of `C2`. -/
def c2Generator : C2 := Multiplicative.ofAdd 1

namespace CentralizerExtension

variable {G : Type*} [Group G] (H : Subgroup G)

/-- The factors in G *_H (H × C₂). -/
def Factor : Bool → Type _
  | false => G
  | true => H × C2

instance factorGroup (b : Bool) : Group (Factor H b) := by cases b <;> dsimp [Factor] <;> infer_instance

/-- The two copies of `H` identified in the amalgamated free product. -/
def inclusion : (b : Bool) → H →* Factor H b
  | false => H.subtype
  | true => (MonoidHom.id H).prod 1

/-- The amalgamated free product `G *_H (H × C₂)`. -/
abbrev Extension := Monoid.PushoutI (inclusion H)

/-- Inclusion of the original group into the centralizer extension. -/
def base : G →* Extension H := Monoid.PushoutI.of (φ := inclusion H) false

/-- Inclusion of `H × C₂` into the centralizer extension. -/
def other : H × C2 →* Extension H := Monoid.PushoutI.of (φ := inclusion H) true

/-- The order-two element contributed by the new central factor. -/
def reflection : Extension H := other H (1,c2Generator)

end CentralizerExtension

end PolyCounterexample.GroupModel
