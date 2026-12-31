module

public import GraphCounting.Wilf.MarkerTable
public import GraphCounting.Wilf.Membership.Burnside

/-! # The class table before removing singleton cycles

A tuple consists of one cycle type of prescribed size and cardinality
in each class. The integer in a cell counts tuples of permutations.
Dividing by the product of the factorials gives the mass in §4.2.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset GraphCounting.Wilf.Membership

variable {ι : Type} [Fintype ι]

noncomputable def positiveTuples (S K : ι → ℕ) : Finset (ι → Multiset ℕ) := by
  classical
  exact Fintype.piFinset fun i => (partitions (S i)).filter fun s => s.card = K i

theorem mem_positiveTuples {S K : ι → ℕ} {f : ι → Multiset ℕ} :
    f ∈ positiveTuples S K ↔
      ∀ i, (f i).sum = S i ∧ (f i).card = K i ∧ ∀ x ∈ f i, 0 < x := by
  classical
  simp only [positiveTuples, Fintype.mem_piFinset, mem_filter, mem_partitions,
    and_left_comm, and_comm]

variable [LinearOrder ι]

noncomputable def positiveCell (S K : ι → ℕ) (A : ι × ι → ℕ) : ℕ :=
  ∑ f ∈ positiveTuples S K with ∀ a ∈ triangle ι, entry f a = A a,
    ∏ i, M (S i) (f i)

end GraphCounting.Wilf.Markers
