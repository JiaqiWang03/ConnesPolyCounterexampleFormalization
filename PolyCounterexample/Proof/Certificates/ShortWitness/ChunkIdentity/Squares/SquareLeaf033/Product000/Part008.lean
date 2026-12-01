module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf033.Product000.Part008.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf033.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart008 : RawPoly :=
  Part008.Block000.blockPart000 ++ Part008.Block001.blockPart001 ++ Part008.Block002.blockPart002 ++
    Part008.Block003.blockPart003 ++ Part008.Block004.blockPart004 ++ Part008.Block005.blockPart005 ++
    Part008.Block006.blockPart006 ++ Part008.Block007.blockPart007 ++ Part008.Block008.blockPart008 ++
    Part008.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf033.Product000
