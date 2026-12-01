module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf070.ProductRight000.Part004.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf070.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart004 : RawPoly :=
  Part004.Block000.blockPart000 ++ Part004.Block001.blockPart001 ++ Part004.Block002.blockPart002 ++
    Part004.Block003.blockPart003 ++ Part004.Block004.blockPart004 ++ Part004.Block005.blockPart005 ++
    Part004.Block006.blockPart006 ++ Part004.Block007.blockPart007 ++ Part004.Block008.blockPart008 ++
    Part004.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf070.ProductRight000
