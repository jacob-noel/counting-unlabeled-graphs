module

public import GraphCounting.Wilf.CycleType
public import GraphCounting.Wilf.Padding

/-! # Cycle types for the Burnside sum

A partition includes all one-cycles. Removing them recovers the cycle
type used by the permutation centralizer formula.
-/

@[expose] public section

namespace GraphCounting.Wilf.Membership

open Finset Equiv Padding

variable {n : ℕ} {s : Multiset ℕ}

/-- Cycle types including fixed points, each appearing once. -/
noncomputable def partitions (n : ℕ) : Finset (Multiset ℕ) :=
  (univ : Finset (Perm (Fin n))).image fullType

/-- The size of the conjugacy class. -/
def M (n : ℕ) (s : Multiset ℕ) := n.factorial / z s

/-- The numerator F_λ counts graphs fixed by one permutation of type λ. -/
def fixedGraphs (s : Multiset ℕ) := 2 ^ E s

/-- Integer part of a class contribution. -/
def A (s : Multiset ℕ) := fixedGraphs s / z s

private theorem remove_ones (hs : s.sum = n) (hp : ∀ x ∈ s, 0 < x) :
    (core 1 s).sum ≤ n ∧ (∀ x ∈ core 1 s, 2 ≤ x) ∧
      n - (core 1 s).sum = s.count 1 := by
  have eq := sum_pad 1 (s.count 1) (core 1 s)
  rw [pad_core, hs, one_mul] at eq
  refine ⟨by omega, ?_, by omega⟩
  intro x hx
  obtain ⟨hx, hne⟩ := Multiset.mem_filter.mp hx
  have := hp x hx
  omega

private theorem class_mul (hs : s.sum = n) (hp : ∀ x ∈ s, 0 < x) :
    classSize n (core 1 s) * z s = n.factorial := by
  obtain ⟨hsum, hlarge, hcount⟩ := remove_ones hs hp
  have eq := classSize_mul n (core 1 s)
  have hz := z_pad (s.count 1) (notMem_core 1 s)
  rw [pad_core, one_pow, one_mul] at hz
  rw [ite_eq_left ⟨hsum, hlarge⟩, hcount, ← hz] at eq
  exact eq

private theorem fullType_iff (hs : s.sum = n) (hp : ∀ x ∈ s, 0 < x)
    (σ : Perm (Fin n)) : fullType σ = s ↔ σ.cycleType = core 1 s := by
  rw [fullType_eq]
  change pad 1 (n - σ.cycleType.sum) σ.cycleType = s ↔ _
  constructor
  · intro h
    have h1 : 1 ∉ σ.cycleType := fun h => by
      have := Perm.two_le_of_mem_cycleType h
      omega
    rw [← h, core_pad _ h1]
  · intro h
    rw [h, (remove_ones hs hp).2.2, pad_core]

theorem mem_partitions :
    s ∈ partitions n ↔ s.sum = n ∧ ∀ x ∈ s, 0 < x := by
  constructor
  · intro h
    obtain ⟨σ, -, rfl⟩ := mem_image.mp h
    refine ⟨fullType_sum σ, ?_⟩
    rw [fullType_eq]
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · rw [(Multiset.mem_replicate.mp h).2]
      exact Nat.one_pos
    · exact lt_of_lt_of_le (by decide : 0 < 2) (Perm.two_le_of_mem_cycleType h)
  · rintro ⟨hs, hp⟩
    have pos : 0 < classSize n (core 1 s) := by
      apply Nat.pos_of_ne_zero
      intro hz
      have h := class_mul hs hp
      rw [hz, zero_mul] at h
      exact (Nat.factorial_pos n).ne' h.symm
    obtain ⟨σ, hσ⟩ := card_pos.mp pos
    exact mem_image.mpr ⟨σ, mem_univ _, (fullType_iff hs hp σ).mpr (mem_filter.mp hσ).2⟩

theorem M_mul_z (h : s ∈ partitions n) : M n s * z s = n.factorial := by
  obtain ⟨hs, hp⟩ := mem_partitions.mp h
  exact Nat.div_mul_cancel ⟨classSize n (core 1 s), by rw [mul_comm, class_mul hs hp]⟩

theorem card_fullType (h : s ∈ partitions n) :
    #{σ : Perm (Fin n) | fullType σ = s} = M n s := by
  obtain ⟨hs, hp⟩ := mem_partitions.mp h
  have hz : z s ≠ 0 := fun he => by
    have eq := M_mul_z h
    rw [he, mul_zero] at eq
    exact (Nat.factorial_pos n).ne' eq.symm
  simp only [fullType_iff hs hp]
  exact Nat.eq_div_of_mul_eq_left hz (class_mul hs hp)

end GraphCounting.Wilf.Membership
