module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf085.Product000.Part010.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf085.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart010 : RawPoly :=
  Part010.Block000.blockPart000 ++ Part010.Block001.blockPart001 ++ Part010.Block002.blockPart002 ++
    Part010.Block003.blockPart003 ++ Part010.Block004.blockPart004 ++ Part010.Block005.blockPart005 ++
    Part010.Block006.blockPart006 ++ Part010.Block007.blockPart007 ++ Part010.Block008.blockPart008 ++
    Part010.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf085.Product000
