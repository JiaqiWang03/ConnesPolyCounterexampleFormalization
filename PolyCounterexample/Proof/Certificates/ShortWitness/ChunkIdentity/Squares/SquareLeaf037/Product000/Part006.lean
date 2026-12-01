module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block000
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block001
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block002
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block003
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block004
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block005
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block006
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block007
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block008
public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Squares.SquareLeaf037.Product000.Part006.Block009

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf037.Product000

open PolyCounterexample.Blueprint.ShortWitness

def tablePart006 : RawPoly :=
  Part006.Block000.blockPart000 ++ Part006.Block001.blockPart001 ++ Part006.Block002.blockPart002 ++
    Part006.Block003.blockPart003 ++ Part006.Block004.blockPart004 ++ Part006.Block005.blockPart005 ++
    Part006.Block006.blockPart006 ++ Part006.Block007.blockPart007 ++ Part006.Block008.blockPart008 ++
    Part006.Block009.blockPart009

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareLeaf037.Product000
