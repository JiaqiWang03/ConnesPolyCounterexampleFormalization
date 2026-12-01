module

public import PolyCounterexample.Proof.Normalization.CompressedCenterMarkov
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator

/-- The star algebra of functions constant on the classes of a finite setoid. -/
def partitionFunctionAlgebra {n : ℕ} (s : Setoid (Fin n)) : StarSubalgebra ℂ (Fin n → ℂ) where
  carrier := {f | ∀ i j, s.r i j → f i = f j}
  zero_mem' := fun _ _ _ => rfl
  one_mem' := fun _ _ _ => rfl
  add_mem' {f g} hf hg := by intro i j h; simp only [Pi.add_apply, hf i j h, hg i j h]
  mul_mem' {f g} hf hg := by intro i j h; simp only [Pi.mul_apply, hf i j h, hg i j h]
  algebraMap_mem' c := fun _ _ _ => rfl
  star_mem' {f} hf := by intro i j h; simp only [Pi.star_apply, hf i j h]

namespace MatrixAbelianAtoms

variable {d : ℕ} [NeZero d] {A : StarSubalgebra ℂ (CMatrix d)} (S : MatrixAbelianAtoms A)

/-- Transport a partition algebra on atom coefficients into the matrix algebra. -/
def partitionAlgebra (s : Setoid (Fin S.count)) : StarSubalgebra ℂ (CMatrix d) :=
  (partitionFunctionAlgebra s).map S.encode

theorem partitionAlgebra_le (s : Setoid (Fin S.count)) : S.partitionAlgebra s ≤ A := by
  rintro X ⟨f, hf, rfl⟩
  exact S.encode_mem f

theorem encodeAverage_mem (s : Setoid (Fin S.count)) (f : Fin S.count → ℂ) :
    S.encode (S.probability.partitionAverage s f) ∈ S.partitionAlgebra s := by
  refine ⟨S.probability.partitionAverage s f, ?_, rfl⟩
  intro i j h
  exact S.probability.partitionAverage_class s h f

theorem encodeAverage_eq_projection (s : Setoid (Fin S.count)) (f : Fin S.count → ℂ) :
    S.encode (S.probability.partitionAverage s f) = matrixTraceProjection (S.partitionAlgebra s) (S.encode f) := by
  symm
  apply matrixTraceProjection_unique _ _ _ (S.encodeAverage_mem s f)
  rintro Y ⟨g, hg, rfl⟩
  change normalizedTrace (star (S.encode g) * (S.encode f -
    S.encode (S.probability.partitionAverage s f))) = 0
  rw [← map_sub, S.encode_pairing, S.probability.pairing_sub_right]
  apply sub_eq_zero.mpr
  rw [← S.probability.partitionAverage_self_adjoint,
    S.probability.partitionAverage_fixed s g hg]

end MatrixAbelianAtoms

end PolyCounterexample.Normalization
