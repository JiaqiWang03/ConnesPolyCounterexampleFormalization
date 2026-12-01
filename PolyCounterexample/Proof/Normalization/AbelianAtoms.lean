module

public import ThomGame.Analysis.MatrixStarBlockUnits
public import ThomGame.Analysis.MatrixPartitionScalarAlgebra
public import ThomGame.Analysis.MatrixProjectionRankTrace
public import PolyCounterexample.Proof.Normalization.MarkovPartition
import Mathlib.Tactic

@[expose] public noncomputable section
namespace PolyCounterexample.Normalization

open ThomGame.Analysis
open scoped BigOperators Matrix.Norms.L2Operator

/-- An actual scalar projection decomposition, constructed below from Wedderburn blocks. -/
structure MatrixAbelianAtoms {d : ℕ} (A : StarSubalgebra ℂ (CMatrix d)) where
  count : ℕ
  proj : Fin count → CMatrix d
  projection : ∀ i, IsStarProjection (proj i)
  nonzero : ∀ i, proj i ≠ 0
  orthogonal : Pairwise (fun i j => proj i * proj j = 0)
  total : ∑ i, proj i = 1
  mem : ∀ i, proj i ∈ A
  spans : ∀ X ∈ A, ∃ c : Fin count → ℂ, matrixPartitionScalarSum proj c = X

variable {d : ℕ} (A : StarSubalgebra ℂ (CMatrix d))

theorem commutative_blocks_subsingleton (S : MatrixSubalgebraStarBlocks A)
    (hcomm : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X) (i : Fin S.count) :
    Subsingleton (Fin (S.size i)) := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  have h := hcomm (matrixStarBlockUnit A S i a a).val (matrixStarBlockUnit A S i a a).property
    (matrixStarBlockUnit A S i a b).val (matrixStarBlockUnit A S i a b).property
  have he : matrixStarBlockUnit A S i a a * matrixStarBlockUnit A S i a b =
      matrixStarBlockUnit A S i a b * matrixStarBlockUnit A S i a a := Subtype.ext h
  rw [matrixStarBlockUnit_mul, matrixStarBlockUnit_mul] at he
  simp only [ite_true, ite_eq_right (Ne.symm hab)] at he
  exact matrixAlgebraicBlockUnit_ne_zero A S.toAlgebraic i a b he

/-- Construct scalar atomic projections for a commutative matrix star algebra. -/
theorem exists_matrixAbelianAtoms
    (hcomm : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X) : Nonempty (MatrixAbelianAtoms A) := by
  classical
  obtain ⟨S⟩ := exists_matrixSubalgebraStarBlocks A
  letI (i : Fin S.count) : Unique (Fin (S.size i)) := {
    default := ⟨0, S.size_pos i⟩
    uniq := fun a => (commutative_blocks_subsingleton A S hcomm i).elim a ⟨0, S.size_pos i⟩ }
  let E : Fin S.count → CMatrix d := fun i => (matrixStarBlockUnit A S i default default).val
  have htotal : ∑ i, E i = 1 := by
    have h := matrixStarBlockUnit_total_diagonal_sum A S
    simp only [Fintype.sum_unique] at h
    have hh := congrArg A.subtype h
    simpa only [E, map_sum, map_one, StarSubalgebra.coe_subtype] using hh
  refine ⟨{
    count := S.count
    proj := E
    projection := fun i => matrixStarRepresentationUnit_diagonal_projection A S A.subtype i default
    nonzero := ?_
    orthogonal := ?_
    total := htotal
    mem := fun i => (matrixStarBlockUnit A S i default default).property
    spans := ?_ }⟩
  · intro i hi
    have h : matrixStarBlockUnit A S i default default = 0 := Subtype.ext hi
    exact matrixAlgebraicBlockUnit_ne_zero A S.toAlgebraic i default default h
  · intro i j hij
    have h := congrArg A.subtype (matrixStarBlockUnit_mul_other A S i j hij default default default default)
    simpa only [E, map_mul, map_zero, StarSubalgebra.coe_subtype] using h
  · intro X hX
    let x : A := ⟨X, hX⟩
    refine ⟨fun i => S.equiv x i default default, ?_⟩
    have h := matrixAlgebraicBlocks_symm_expansion A S.toAlgebraic (S.equiv x)
    change S.equiv.symm (S.equiv x) = _ at h
    rw [S.equiv.symm_apply_apply] at h
    simp only [Fintype.sum_unique] at h
    have hh := congrArg A.subtype h
    simpa only [E, x, map_sum, map_smul, matrixPartitionScalarSum, StarSubalgebra.coe_subtype] using hh.symm

end PolyCounterexample.Normalization
