module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf053.ProductRight000.Part000.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf053.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart000 : RawPoly :=
  Part000.Block000.blockPart000 ++ Part000.Block001.blockPart001 ++ Part000.Block002.blockPart002 ++
    Part000.Block003.blockPart003 ++ Part000.Block004.blockPart004 ++ Part000.Block005.blockPart005 ++
    Part000.Block006.blockPart006 ++ Part000.Block007.blockPart007 ++ Part000.Block008.blockPart008 ++
    Part000.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf053.ProductRight000
