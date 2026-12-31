module

public import GraphCounting.Wilf.Membership.Burnside
public import GraphCounting.Wilf.ResidualLoss

/-! # Cycle types with a cap on their number of parts

The cap counts slots. A type with fewer parts leaves the unused slots
empty. At length one each empty slot accounts for one unit of loss.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset GraphCounting.Wilf.Membership Padding

variable {n c m d : ℕ} {s : Multiset ℕ}

/-- The contribution of one cycle type to the Burnside sum. -/
def weight (s : Multiset ℕ) : ℚ := (2 : ℚ) ^ E s / z s

noncomputable def types (n c : ℕ) := (partitions n).filter fun s => s.card ≤ c

theorem mem_types : s ∈ types n c ↔
    s.sum = n ∧ (∀ x ∈ s, 0 < x) ∧ s.card ≤ c := by
  rw [types, mem_filter, mem_partitions, and_assoc]

/-- Equation (2.3), with all singleton cycles retained. -/
noncomputable def F (n c : ℕ) : ℚ := ∑ s ∈ types n c, weight s

theorem card_le (hs : s ∈ partitions n) : s.card ≤ n := by
  obtain ⟨rfl, hp⟩ := mem_partitions.mp hs
  simpa using Multiset.card_nsmul_le_sum (a := 1) hp

/-- At full capacity the oracle is ordinary graph enumeration. -/
theorem full (n : ℕ) : F n n = u n := by
  have all : types n n = partitions n := filter_true_of_mem (fun _ h => card_le h)
  rw [F, all, burnside_rational]
  simp only [weight, fixedGraphs, Nat.cast_pow, Nat.cast_ofNat]

noncomputable def layer (n c m d : ℕ) :=
  (types n c).filter fun s => slotLoss m c s = d

theorem mem_layer : s ∈ layer n c m d ↔
    s.sum = n ∧ (∀ x ∈ s, 0 < x) ∧ s.card ≤ c ∧ slotLoss m c s = d := by
  simp only [layer, mem_filter, mem_types, and_assoc]

/-- Partition the capped sum according to loss against the new cycle. -/
theorem by_loss (n c m : ℕ) :
    F n c = ∑ d ∈ range (m*c + 1), ∑ s ∈ layer n c m d, weight s := by
  have cover : ∀ s ∈ types n c, slotLoss m c s ∈ range (m*c + 1) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  exact (sum_fiberwise_of_maps_to cover weight).symm

theorem unit_loss (c : ℕ) (s : Multiset ℕ) : slotLoss 1 c s = c - s.card := by
  simp [slotLoss, gcdSum]

/-- The defect interval in equation (3.1) selects exactly the requested cap. -/
theorem by_defect (hc : c ≤ n) :
    F n c = ∑ d ∈ Icc (n-c) n, ∑ s ∈ layer n n 1 d, weight s := by
  have cover : ∀ s ∈ types n c, slotLoss 1 n s ∈ Icc (n-c) n := by
    intro s hs
    have := (mem_types.mp hs).2.2
    rw [unit_loss, mem_Icc]
    omega
  rw [F, ← sum_fiberwise_of_maps_to cover]
  refine sum_congr rfl fun d hd => ?_
  have := (mem_Icc.mp hd).1
  have eq : {s ∈ types n c | slotLoss 1 n s = d} = layer n n 1 d := by
    ext s
    simp only [mem_filter, mem_types, mem_layer, unit_loss, and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    omega
  rw [eq]

end GraphCounting.Wilf.Capped
