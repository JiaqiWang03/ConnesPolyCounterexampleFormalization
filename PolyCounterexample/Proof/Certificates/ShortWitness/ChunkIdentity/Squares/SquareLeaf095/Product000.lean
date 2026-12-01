module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Factor000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.ProductLeft000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.ProductRight000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf095.Product000.Part007

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf095.Product000

open PolyCounterexample.Blueprint.ShortWitness

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006 ++ tablePart007

theorem table_eq : RawPoly.blockWeightedSquare Factor000.q = table := by
  rw [RawPoly.blockWeightedSquare, Factor000.blockProduct_split,
    ← ProductLeft000.input, ← ProductRight000.input,
    ProductLeft000.table_eq, ProductRight000.table_eq]
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf095.Product000
