module

public import PolyCounterexample.Proof.Normalization.MarkovPartition

@[expose] public section
namespace PolyCounterexample.Checked

/-- The Markov-partition estimate used to construct central partitions. -/
theorem markov_partition_estimate : MarkovPartitionEstimate :=
  Normalization.markov_partition_estimate

end PolyCounterexample.Checked
