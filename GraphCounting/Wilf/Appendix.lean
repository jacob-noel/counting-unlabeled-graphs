module

public import GraphCounting.Wilf.AppendixMembership
public import GraphCounting.Wilf.AppendixOracle
public import GraphCounting.Wilf.SingletonBatch

/-! # Appendix A. Two weighted counts of derangements

The membership proofs are D_mem and Z_mem. The following two
interfaces feed the common class reduction from §4.3 onwards.
-/

@[expose] public section

namespace GraphCounting.Wilf.Appendix

theorem positive_D : Markers.PositiveOracle D := by
  intro X ι _ _ src B S K A
  exact positiveCellBatch .all

theorem positive_Z : Markers.PositiveOracle Z := by
  intro X ι _ _ src B S K A
  exact positiveCellBatch .cross

end GraphCounting.Wilf.Appendix
