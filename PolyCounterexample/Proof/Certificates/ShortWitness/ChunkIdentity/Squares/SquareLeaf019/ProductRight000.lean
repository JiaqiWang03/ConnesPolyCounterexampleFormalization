module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.Factor000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf019.ProductRight000.Part006

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf019.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def input : RawPoly :=
  (RawPoly.adjointFactor Factor000.q).drop ((RawPoly.adjointFactor Factor000.q).length / 2)

def table : RawPoly :=
  tablePart000 ++ tablePart001 ++ tablePart002 ++
    tablePart003 ++ tablePart004 ++ tablePart005 ++
    tablePart006

theorem table_eq :
    RawPoly.blockSum (fun a ↦ RawPoly.blockSum (fun b ↦ RawPoly.normalize [RawPoly.productTerm a b]) 8
      (RawPoly.ofFactor Factor000.q)) 7 input = table := by
  decide +kernel

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf019.ProductRight000
