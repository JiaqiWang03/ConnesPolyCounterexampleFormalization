module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf055.ProductRight000.Part004.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf055.ProductRight000.Part004.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf055.ProductRight000.Part004.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf055.ProductRight000.Part004.Block003

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055.ProductRight000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart004 : RawPoly :=
  Part004.Block000.blockPart000 ++ Part004.Block001.blockPart001 ++ Part004.Block002.blockPart002 ++
    Part004.Block003.blockPart003

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf055.ProductRight000
