module

public import GraphCounting.Wilf.CappedBatch
public import GraphCounting.Wilf.Derangements

/-! # The two derangement tables

For either table, taking the cycle type leaves exactly c parts of size
at least two. Here M counts the permutations of one type. The remaining
power of two chooses the eligible edge orbits.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership

inductive Mode
  | all
  | cross

def Mode.exponent : Mode → Multiset ℕ → ℕ
  | .all => E
  | .cross => G

def Mode.table : Mode → ℕ → ℕ → ℕ
  | .all => D
  | .cross => Z

variable {n c m j k d : ℕ} {s : Multiset ℕ}

abbrev admissible (c : ℕ) (s : Multiset ℕ) := s.card = c ∧ ∀ x ∈ s, 2 ≤ x

def types (n c : ℕ) := (partitions n).filter (admissible c)

theorem mem_types : s ∈ types n c ↔ s.sum = n ∧ admissible c s := by
  rw [types, mem_filter, mem_partitions]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, fun x hx => lt_of_lt_of_le (by decide : 0 < 2) (h.2.2 x hx)⟩, h.2⟩⟩

theorem classSize_eq (hs : s ∈ types n c) : classSize n s = M n s := by
  obtain ⟨size, _, bound⟩ := mem_types.mp hs
  have h := classSize_mul n s
  rw [ite_eq_left ⟨size.le, bound⟩, size, Nat.sub_self, Nat.factorial_zero, one_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (z_pos bound) (h.trans (M_mul_z (mem_filter.mp hs).1).symm)

theorem table_eq (w : Mode) (n c : ℕ) :
    w.table n c = ∑ s ∈ types n c, M n s * 2^w.exponent s := by
  have eq : w.table n c = ∑ σ ∈ fibre n n c, 2 ^ w.exponent σ.cycleType := by
    cases w <;> rfl
  rw [eq, sum_classes n n c (fun s => 2^w.exponent s) (types n c)]
  · exact sum_congr rfl fun _ h => by rw [classSize_eq h]
  · intro σ h
    exact mem_types.mpr ⟨(mem_fibre.mp h).1, (mem_fibre.mp h).2,
      fun _ => Equiv.Perm.two_le_of_mem_cycleType⟩
  · intro s hs
    exact ⟨(mem_types.mp hs).1, (mem_types.mp hs).2.1⟩

theorem table_le (w : Mode) (n c : ℕ) : w.table n c ≤ Capped.count n c := by
  rw [table_eq, Capped.count]
  refine le_trans ?_ (sum_le_sum_of_subset (s := types n c)
    (f := fun s => M n s * fixedGraphs s) ?_)
  · refine sum_le_sum fun s _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
    cases w with
    | all => exact le_rfl
    | cross => exact Nat.le_add_right _ _
  · intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_types.mp hs).2.1.le⟩

def layer (n c m d : ℕ) := (types n c).filter fun s => slotLoss m c s = d

def residual (m j k d : ℕ) := (Capped.residual m j k d).filter (admissible k)

theorem mem_layer : s ∈ layer n c m d ↔ s ∈ Capped.layer n c m d ∧ admissible c s := by
  rw [layer, mem_filter, mem_types, Capped.mem_layer]
  exact ⟨fun h => ⟨⟨h.1.1, fun x hx => lt_of_lt_of_le (by decide : 0 < 2) (h.1.2.2 x hx),
    h.1.2.1.le, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2.2⟩⟩

theorem remove (size : n+j = m*c) (hs : s ∈ layer n c m d) :
    core m s ∈ residual m j (c-s.count m) d := by
  obtain ⟨h, hc, hp⟩ := mem_layer.mp hs
  have card := card_pad m (s.count m) (core m s)
  rw [pad_core] at card
  exact mem_filter.mpr ⟨Capped.remove_copies size h, by omega,
    fun x hx => hp x (Multiset.mem_of_le (core_le _ _) hx)⟩

theorem restore (hm : 2 ≤ m) (size : n+j = m*c) (hk : k ≤ c)
    (hs : s ∈ residual m j k d) : pad m (c-k) s ∈ layer n c m d := by
  obtain ⟨h, hc, hp⟩ := mem_filter.mp hs
  refine mem_layer.mpr ⟨Capped.restore_copies (by omega) size hk h, ?_, ?_⟩
  · rw [card_pad, hc]
    omega
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact (Multiset.mem_replicate.mp hx).2.symm ▸ hm
    · exact hp x hx

end GraphCounting.Wilf.Appendix
