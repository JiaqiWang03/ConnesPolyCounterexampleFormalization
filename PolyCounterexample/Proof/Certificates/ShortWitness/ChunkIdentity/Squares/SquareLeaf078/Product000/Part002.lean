module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf078.Product000.Part002.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf078.Product000.Part002.Block001

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart002 : RawPoly :=
  Part002.Block000.blockPart000 ++ Part002.Block001.blockPart001

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf078.Product000
