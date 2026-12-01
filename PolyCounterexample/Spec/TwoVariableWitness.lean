module

public import PolyCounterexample.Spec.TwoVariableEvaluation
public import PolyCounterexample.Proof.TwoVariable.Interpolation

@[expose] public noncomputable section
namespace PolyCounterexample.TwoVariable

open Quartic Matrix
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℚ A]

/-- The Hermitian payload specified in B.2, in the eight-leaf basis. -/
def witnessPayload (ds : Symbol → A) : Matrix (Fin 8) (Fin 8) A :=
  ![![ds 15,ds 0,ds 1,ds 2,ds 3,ds 4,(1/2:ℚ) • ds 21,0],
    ![star (ds 0),ds 16,ds 5,ds 6,ds 7,ds 8,0,0],
    ![star (ds 1),star (ds 5),ds 17,ds 9,ds 10,ds 11,0,0],
    ![star (ds 2),star (ds 6),star (ds 9),ds 18,ds 12,ds 13,0,0],
    ![star (ds 3),star (ds 7),star (ds 10),star (ds 12),ds 19,ds 14,0,0],
    ![star (ds 4),star (ds 8),star (ds 11),star (ds 13),star (ds 14),ds 20,0,0],
    ![(1/2:ℚ) • ds 21,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0]]

/-- Extract the 22 dictionary entries from a Hermitian payload matrix. -/
def payloadSymbols (H : Matrix (Fin 8) (Fin 8) A) : Symbol → A :=
  ![H 0 1,H 0 2,H 0 3,H 0 4,H 0 5,H 1 2,H 1 3,H 1 4,H 1 5,H 2 3,
    H 2 4,H 2 5,H 3 4,H 3 5,H 4 5,H 0 0,H 1 1,H 2 2,H 3 3,H 4 4,H 5 5,H 0 6+H 6 0]

/-- Change scalars in the interpolation matrix from `ℚ` to `A`. -/
def interpolationOver : Matrix (Fin 8) (Fin 8) A := interpolationMatrix.map (algebraMap ℚ A)

/-- Change scalars in the inverse interpolation matrix from `ℚ` to `A`. -/
def inverseOver : Matrix (Fin 8) (Fin 8) A := interpolationInverse.map (algebraMap ℚ A)

/-- Transform the Hermitian payload into the leaf-coordinate basis. -/
def witnessLeafBlock (ds : Symbol → A) : Matrix (Fin 8) (Fin 8) A :=
  inverseOver*witnessPayload ds*inverseOverᵀ

/-- Root, three first-level vertices, then eight leaves. -/
def blockEigenvalue : Fin 12 → ℚ := ![0,1/4,1/2,3/4,1/4,1/2,3/4,1/4,1/2,3/4,1/4,1/2]

/-- Assign each leaf to one of the three first-level vertices. -/
def leafParent : Fin 8 → Fin 3 := ![0,0,0,1,1,1,2,2]

/-- The adjacency coefficients of the root-three-eight tree. -/
def treeAdjacency (i j : Fin 12) : ℚ :=
  if (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 3) ∨ (j.val = 0 ∧ 1 ≤ i.val ∧ i.val ≤ 3) then 1
  else if hi : 4 ≤ i.val then
    if j.val = (leafParent ⟨i.val-4,by omega⟩).val+1 then 1 else 0
  else if hj : 4 ≤ j.val then
    if i.val = (leafParent ⟨j.val-4,by omega⟩).val+1 then 1 else 0
  else 0

/-- The diagonal matrix of eigenvalues at the twelve tree vertices. -/
def witnessX : Matrix (Fin 12) (Fin 12) A :=
  Matrix.diagonal (fun i => algebraMap ℚ A (blockEigenvalue i))

/-- Combine the tree adjacency matrix with the payload in the leaf block. -/
def witnessYUnscaled (ds : Symbol → A) : Matrix (Fin 12) (Fin 12) A := fun i j =>
  algebraMap ℚ A (treeAdjacency i j)+
    if hi : 4 ≤ i.val then
      if hj : 4 ≤ j.val then witnessLeafBlock ds ⟨i.val-4,by omega⟩ ⟨j.val-4,by omega⟩ else 0
    else 0

/-- Scale the adjacency-and-payload matrix to a contraction. -/
def witnessY (ds : Symbol → A) : Matrix (Fin 12) (Fin 12) A :=
  (2^16:ℚ)⁻¹ • witnessYUnscaled ds

end PolyCounterexample.TwoVariable
