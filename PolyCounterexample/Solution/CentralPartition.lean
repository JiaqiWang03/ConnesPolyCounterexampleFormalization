module

public import PolyCounterexample.Proof.Normalization.CentralPartition

@[expose] public section
namespace PolyCounterexample.Checked

/-- The central partition of unity and its approximation estimate. -/
theorem central_partition_estimate : CentralPartitionEstimate :=
  Normalization.central_partition_estimate

end PolyCounterexample.Checked
