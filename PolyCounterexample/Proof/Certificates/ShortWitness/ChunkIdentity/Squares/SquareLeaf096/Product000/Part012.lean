module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf096.Product000.Part012.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf096.Product000.Part012.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf096.Product000.Part012.Block002

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf096.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart012 : RawPoly :=
  Part012.Block000.blockPart000 ++ Part012.Block001.blockPart001 ++ Part012.Block002.blockPart002

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf096.Product000
