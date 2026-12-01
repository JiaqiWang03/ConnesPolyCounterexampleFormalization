#!/bin/sh
set -eu
cd "$(dirname "$0")"

# Compile the large certificates sequentially to limit peak memory.
for certificate in IntegerData.CheckGram QuarticRepresentative QuarticCollectionData QuarticExpansion QuarticSupportData ShortWitness.ChunkIdentity
do
  LEAN_NUM_THREADS=1 lake build "PolyCounterexample.Proof.Certificates.$certificate"
done
lake build PolyCounterexample.Solution.All PolyCounterexample
lake env lean Verification.lean
