module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

@[expose] public section
namespace PolyCounterexample.FinitePair

/-- The finite class-two group for either one or three coefficient generators.
The central coordinate records the crossings between the scalar and vector roots. -/
@[ext] structure GroupData (r : ℕ) where
  scalar : ZMod 5
  vector : Fin r → ZMod 5
  central : Fin r → ZMod 5
  deriving DecidableEq, Fintype

namespace GroupData

variable {r : ℕ}

instance : One (GroupData r) := ⟨⟨0, 0, 0⟩⟩

instance : Mul (GroupData r) := ⟨fun g h =>
  ⟨g.scalar + h.scalar, g.vector + h.vector,
    fun i => g.central i + h.central i + g.scalar * h.vector i⟩⟩

instance : Inv (GroupData r) := ⟨fun g =>
  ⟨-g.scalar, -g.vector, fun i => -g.central i + g.scalar * g.vector i⟩⟩

/-- The scalar coordinate of the identity is zero. -/
@[simp] theorem one_scalar : (1 : GroupData r).scalar = 0 := rfl

/-- The vector coordinate of the identity is zero. -/
@[simp] theorem one_vector : (1 : GroupData r).vector = 0 := rfl

/-- The central coordinate of the identity is zero. -/
@[simp] theorem one_central : (1 : GroupData r).central = 0 := rfl

/-- Multiplication adds scalar coordinates. -/
@[simp] theorem mul_scalar (g h : GroupData r) : (g * h).scalar = g.scalar + h.scalar := rfl

/-- Multiplication adds vector coordinates. -/
@[simp] theorem mul_vector (g h : GroupData r) : (g * h).vector = g.vector + h.vector := rfl

/-- Multiplication adds central coordinates and the scalar-vector crossing term. -/
@[simp] theorem mul_central (g h : GroupData r) (i : Fin r) :
    (g * h).central i = g.central i + h.central i + g.scalar * h.vector i := rfl

/-- Inversion negates the scalar coordinate. -/
@[simp] theorem inv_scalar (g : GroupData r) : g⁻¹.scalar = -g.scalar := rfl

/-- Inversion negates the vector coordinate. -/
@[simp] theorem inv_vector (g : GroupData r) : g⁻¹.vector = -g.vector := rfl

/-- Inversion negates the central coordinate and adds the crossing correction. -/
@[simp] theorem inv_central (g : GroupData r) (i : Fin r) :
    g⁻¹.central i = -g.central i + g.scalar * g.vector i := rfl

instance : Group (GroupData r) where
  mul_assoc g h k := by ext i <;> simp <;> ring
  one_mul g := by ext i <;> simp
  mul_one g := by ext i <;> simp
  inv_mul_cancel g := by ext i <;> simp <;> ring

/-- Embed a scalar coefficient into the group. -/
def scalarRoot (a : ZMod 5) : GroupData r := ⟨a, 0, 0⟩

/-- Embed a vector coefficient into the group. -/
def vectorRoot (b : Fin r → ZMod 5) : GroupData r := ⟨0, b, 0⟩

/-- Embed a central coefficient into the group. -/
def centralRoot (c : Fin r → ZMod 5) : GroupData r := ⟨0, 0, c⟩

end GroupData

end PolyCounterexample.FinitePair
