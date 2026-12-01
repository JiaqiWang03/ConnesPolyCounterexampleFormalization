module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf098.ProductRight000.Part003.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf098.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart003 : RawPoly :=
  Part003.Block000.blockPart000 ++ Part003.Block001.blockPart001 ++ Part003.Block002.blockPart002 ++
    Part003.Block003.blockPart003 ++ Part003.Block004.blockPart004 ++ Part003.Block005.blockPart005 ++
    Part003.Block006.blockPart006 ++ Part003.Block007.blockPart007 ++ Part003.Block008.blockPart008 ++
    Part003.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf098.ProductRight000
