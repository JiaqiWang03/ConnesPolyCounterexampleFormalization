module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf044.ProductRight000.Part005.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf044.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart005 : RawPoly :=
  Part005.Block000.blockPart000 ++ Part005.Block001.blockPart001 ++ Part005.Block002.blockPart002 ++
    Part005.Block003.blockPart003 ++ Part005.Block004.blockPart004 ++ Part005.Block005.blockPart005 ++
    Part005.Block006.blockPart006 ++ Part005.Block007.blockPart007 ++ Part005.Block008.blockPart008 ++
    Part005.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf044.ProductRight000
