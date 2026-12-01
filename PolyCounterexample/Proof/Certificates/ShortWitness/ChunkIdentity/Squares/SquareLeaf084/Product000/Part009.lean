module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf084.Product000.Part009.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf084.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart009 : RawPoly :=
  Part009.Block000.blockPart000 ++ Part009.Block001.blockPart001 ++ Part009.Block002.blockPart002 ++
    Part009.Block003.blockPart003 ++ Part009.Block004.blockPart004 ++ Part009.Block005.blockPart005 ++
    Part009.Block006.blockPart006 ++ Part009.Block007.blockPart007 ++ Part009.Block008.blockPart008 ++
    Part009.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf084.Product000
