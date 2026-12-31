module

public import GraphCounting.Wilf.LocalDivisionGraph
public import GraphCounting.Wilf.Membership.PartitionTime

/-! # The ordered cycle lengths of a type

Reading the multiplicity fields from left to right produces the
interval lengths used by the standard permutation in §9.
-/

@[expose] public section

namespace GraphCounting.Wilf.Consecutive

open LocalDivision.Unrestricted Membership.PartitionWord

variable {n : ℕ}

def typeWord (s : Shape n) := List.ofFn (encode s.val s.property)

def lengths (s : Shape n) : List ℕ := pieces n (typeWord s)

theorem lengths_type (s : Shape n) : (lengths s : Multiset ℕ) = s.val :=
  decode_encode s.val s.property

theorem lengths_size (s : Shape n) : (lengths s).sum = n := by
  have size := (Membership.mem_partitions.mp s.property).1
  rw [← lengths_type s] at size
  exact size

theorem lengths_pos (s : Shape n) : ∀ j ∈ lengths s, 0 < j :=
  fun j hj => positive (n := n) (w := typeWord s) j hj

theorem lengths_order (s : Shape n) : (lengths s).Pairwise (· ≤ ·) := by
  unfold lengths pieces
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun _ _ => List.pairwise_replicate.mpr (Or.inr le_rfl)
  apply List.pairwise_lt_range.imp
  intro i j h x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  exact Nat.succ_le_succ h.le

end GraphCounting.Wilf.Consecutive
