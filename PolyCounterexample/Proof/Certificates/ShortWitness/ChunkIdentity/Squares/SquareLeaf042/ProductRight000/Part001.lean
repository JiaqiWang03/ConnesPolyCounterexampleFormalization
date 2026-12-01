module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf042.ProductRight000.Part001.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf042.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart001 : RawPoly :=
  Part001.Block000.blockPart000 ++ Part001.Block001.blockPart001 ++ Part001.Block002.blockPart002 ++
    Part001.Block003.blockPart003 ++ Part001.Block004.blockPart004 ++ Part001.Block005.blockPart005 ++
    Part001.Block006.blockPart006 ++ Part001.Block007.blockPart007 ++ Part001.Block008.blockPart008 ++
    Part001.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf042.ProductRight000
