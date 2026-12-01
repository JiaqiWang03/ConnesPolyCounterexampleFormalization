module

public import PolyCounterexample.Spec.HyperfiniteFactor
public import PolyCounterexample.Proof.OperatorAlgebra.HyperfiniteFactor
public import PolyCounterexample.Proof.OperatorAlgebra.FiniteSubgroupAlgebra
public import PolyCounterexample.Proof.OperatorAlgebra.FourierStrongLimit

@[expose] public noncomputable section
namespace PolyCounterexample.HyperfiniteModel

open GroupModel
local instance hyperfiniteLevelFintype (n : ℕ) : Fintype (level n) := Fintype.ofFinite _

/-- The finitary-permutation group factor is hyperfinite via its finite-subgroup Fourier approximations. -/
theorem concrete_hyperfinite : IsHyperfinite (groupVonNeumann Group) := by
  refine ⟨fun n => subgroupAlgebra (level n),subgroupAlgebra_monotone.comp level_monotone,
    fun n => subgroupAlgebra_finite (level n),fun n => subgroupAlgebra_le (level n),?_⟩
  intro T hT
  exact ⟨fourierApproximation T,fun n => subgroupFourier_mem_subgroupAlgebra (level n) T,
    fun n => subgroupFourier_norm_le (level n) T hT,fun v => fourierApproximation_strong T hT v⟩

/-- The concrete separable II₁ factor together with its hyperfiniteness proof. -/
theorem concrete_hyperfinite_factor : ConcreteHyperfiniteFactor := ⟨concrete_factor,concrete_hyperfinite⟩

/-- The concrete hyperfinite factor has the required finite-matrix moment approximation property. -/
theorem concrete_factor_matrix_moments : ConcreteFactorMatrixMoments := matrix_moment_approximation

end PolyCounterexample.HyperfiniteModel
