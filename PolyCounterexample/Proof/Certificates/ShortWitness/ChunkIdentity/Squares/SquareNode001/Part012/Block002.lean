module

public import PolyCounterexample.Proof.Certificates.ShortWitness.ChunkIdentity.Common

@[expose] public section
set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

namespace PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode001.Part012.Block002

open PolyCounterexample.Blueprint.ShortWitness

def blockPart002 : RawPoly :=
  [
    ([6, 6, 6, -5], ((26749 : ℚ) / 192000000000000)),
    ([6, 6, 6, -4], ((-22079 : ℚ) / 96000000000000)),
    ([6, 6, 6, -3], ((37063 : ℚ) / 192000000000000)),
    ([6, 6, 6, -2], ((309869 : ℚ) / 576000000000000)),
    ([6, 6, 6, -1], ((78457 : ℚ) / 144000000000000)),
    ([6, 6, 6, 2], ((-6233 : ℚ) / 32000000000000)),
    ([6, 6, 6, 3], ((11081 : ℚ) / 38400000000000)),
    ([6, 6, 6, 4], ((-6397 : ℚ) / 57600000000000)),
    ([6, 6, 6, 6], ((-432157 : ℚ) / 576000000000000))]

end PolyCounterexample.Blueprint.ShortWitness.ChunkIdentity.SquareNode001.Part012.Block002
