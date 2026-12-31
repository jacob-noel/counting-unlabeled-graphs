module

public import GraphCounting.Wilf.ClassCellData
import Mathlib.Tactic.Ring

/-! # Inserting distinguished singleton cycles

Inserting h ones increases every gcd involving a new part by one.
For the integer cell weights, the factor 1/h! in (4.6) becomes a
binomial coefficient. It chooses the labels of the distinguished ones.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Padding GraphCounting.Wilf.Membership

variable {s : Multiset ℕ} {n : ℕ}

theorem pad_ones_mem (h : ℕ) (hs : s ∈ partitions n) : pad 1 h s ∈ partitions (h+n) := by
  obtain ⟨eq, pos⟩ := mem_partitions.mp hs
  refine mem_partitions.mpr ⟨by simp [eq], fun x hx => ?_⟩
  rcases Multiset.mem_add.mp hx with hx | hx
  · rw [(Multiset.mem_replicate.mp hx).2]
    decide
  exact pos x hx

private theorem split_z (s : Multiset ℕ) :
    z s = (s.count 1).factorial * z (core 1 s) := by
  simpa only [pad_core, one_pow, one_mul] using z_pad (s.count 1) (notMem_core 1 s)

theorem count_ones (h : ℕ) (s : Multiset ℕ) :
    (pad 1 h s).count 1 = h + s.count 1 := by simp [pad]

private theorem z_with_marked_ones (h : ℕ) (s : Multiset ℕ) :
    ((pad 1 h s).count 1).choose h * h.factorial * z s = z (pad 1 h s) := by
  rw [count_ones, split_z s, ← mul_assoc]
  have fact := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right h (s.count 1))
  rw [Nat.add_sub_cancel_left] at fact
  rw [fact]
  have hpad : pad 1 (h + s.count 1) (core 1 s) = pad 1 h s := by
    rw [pad, Multiset.replicate_add, add_assoc]
    exact congrArg (pad 1 h) (pad_core 1 s)
  rw [← hpad, z_pad _ (notMem_core 1 s), one_pow, one_mul]

/-- Count a permutation with h distinguished fixed points, choosing
the labels first on the left and the fixed points last on the right. -/
theorem mark_ones (h : ℕ) (hs : s ∈ partitions n) :
    (h+n).choose h * M n s =
      ((pad 1 h s).count 1).choose h * M (h+n) (pad 1 h s) := by
  have hz : 0 < z s := Nat.pos_of_dvd_of_pos
    (show z s ∣ n.factorial from ⟨M n s, by rw [mul_comm, M_mul_z hs]⟩)
    (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos h) hz)
  calc
    _ = (h+n).choose h * h.factorial * (M n s * z s) := by ring
    _ = (h+n).factorial := by
      rw [M_mul_z hs]
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right h n)
    _ = M (h+n) (pad 1 h s) * z (pad 1 h s) := (M_mul_z (pad_ones_mem h hs)).symm
    _ = _ := by rw [← z_with_marked_ones]; ring

theorem M_eq_classSize (hs : s.sum = n) (hp : ∀ x ∈ s, 2 ≤ x) :
    M n s = classSize n s := by
  apply Nat.eq_of_mul_eq_mul_right (z_pos hp)
  have part : s ∈ partitions n :=
    mem_partitions.mpr ⟨hs, fun x hx => Nat.lt_of_lt_of_le (by decide) (hp x hx)⟩
  rw [M_mul_z part]
  have eq := classSize_mul n s
  rw [ite_eq_left ⟨hs.le, hp⟩] at eq
  simpa [hs] using eq.symm

theorem cross_ones (h : ℕ) (s t : Multiset ℕ) :
    cross (pad 1 h s) t = h * t.card + cross s t := by
  simp [cross, sum_map_pad, gcdSum]

variable {ι : Type} [LinearOrder ι]

def insertOnes (h : ι → ℕ) (f : ι → Multiset ℕ) (i : ι) := pad 1 (h i) (f i)

/-- Number of new pairs in one entry of the upper triangle. Here k
records the numbers of cycles before any of the h ones are inserted. -/
def newPairs (k h : ι → ℕ) (a : ι × ι) : ℕ :=
  if a.1 = a.2 then (h a.1).choose 2 + h a.1 * k a.1
  else h a.1 * (h a.2 + k a.2) + h a.2 * k a.1

theorem entry_insertOnes {f : ι → Multiset ℕ} {k : ι → ℕ}
    (hc : ∀ i, (f i).card = k i) (h : ι → ℕ) (a : ι × ι) :
    entry (insertOnes h f) a = entry f a + newPairs k h a := by
  unfold entry newPairs insertOnes
  split
  · simp [G_pad, gcdSum, hc, add_assoc]
  · rw [cross_ones, cross_comm (f a.1), cross_ones, cross_comm (f a.2)]
    simp only [card_pad, hc]
    omega

end GraphCounting.Wilf.Markers
