module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf060.ProductLeft000.Part006.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf060.ProductLeft000.Part006.Block001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf060.ProductLeft000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart006 : RawPoly :=
  Part006.Block000.blockPart000 ++ Part006.Block001.blockPart001

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf060.ProductLeft000
