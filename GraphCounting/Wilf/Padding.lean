module

public import GraphCounting.Wilf.Derangements
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Ring

/-! # Inserting cycles of a prescribed length

A padded type has a unique core with no part of length `m`. Its loss from
the maximum possible gcd sum is independent of the amount of padding.
All size constraints below use addition, so the formulas also apply when
the total size is smaller than `m` times the number of parts.
-/

@[expose] public section

namespace GraphCounting.Wilf.Padding

/-- Insert `t` parts of size `m`. -/
def pad (m t : ℕ) (s : Multiset ℕ) : Multiset ℕ := Multiset.replicate t m + s

/-- Remove all occurrences of the prescribed size. -/
def core (m : ℕ) (s : Multiset ℕ) : Multiset ℕ := s.filter fun x => ¬m = x

@[simp] theorem pad_zero (m : ℕ) (s : Multiset ℕ) : pad m 0 s = s := by simp [pad]

theorem pad_succ (m t : ℕ) (s : Multiset ℕ) :
    pad m (t + 1) s = m ::ₘ pad m t s := by
  simp [pad, Multiset.replicate_succ]

@[simp] theorem card_pad (m t : ℕ) (s : Multiset ℕ) :
    (pad m t s).card = t + s.card := by simp [pad]

@[simp] theorem sum_pad (m t : ℕ) (s : Multiset ℕ) :
    (pad m t s).sum = m * t + s.sum := by simp [pad, Nat.mul_comm]

@[simp] theorem count_pad {m : ℕ} (t : ℕ) {s : Multiset ℕ} (h : m ∉ s) :
    (pad m t s).count m = t := by simp [pad, Multiset.count_eq_zero.mpr h]

@[simp] theorem notMem_core (m : ℕ) (s : Multiset ℕ) : m ∉ core m s := by simp [core]

theorem core_le (m : ℕ) (s : Multiset ℕ) : core m s ≤ s := Multiset.filter_le _ _

@[simp] theorem pad_core (m : ℕ) (s : Multiset ℕ) : pad m (s.count m) (core m s) = s := by
  rw [pad, ← Multiset.filter_eq, core, Multiset.filter_add_not]

@[simp] theorem core_pad {m : ℕ} (t : ℕ) {s : Multiset ℕ} (h : m ∉ s) :
    core m (pad m t s) = s := by
  have eq := pad_core m (pad m t s)
  rw [count_pad t h] at eq
  unfold pad at eq
  exact add_left_cancel eq

theorem large_pad {m : ℕ} (hm : 2 ≤ m) (t : ℕ) {s : Multiset ℕ} (hs : ∀ x ∈ s, 2 ≤ x) :
    ∀ x ∈ pad m t s, 2 ≤ x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with h | h
  · rw [(Multiset.mem_replicate.mp h).2]
    exact hm
  · exact hs x h

/-- Any previously prescribed additive statistic has a known shift. -/
theorem sum_map_pad (f : ℕ → ℕ) (m t : ℕ) (s : Multiset ℕ) :
    ((pad m t s).map f).sum = t * f m + (s.map f).sum := by
  simp [pad]

theorem gcdSum_pad (m t : ℕ) (s : Multiset ℕ) :
    gcdSum m (pad m t s) = t * m + gcdSum m s := by
  simp [gcdSum, sum_map_pad]

/-- Separate the pairs of core cycles, pairs of new cycles and mixed pairs. -/
theorem G_pad (m t : ℕ) (s : Multiset ℕ) :
    G (pad m t s) = G s + m * t.choose 2 + t * gcdSum m s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pad_succ, G_cons, ih, gcdSum_pad, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

theorem support_pad_succ (m t : ℕ) (s : Multiset ℕ) :
    (pad m (t + 1) s).toFinset = insert m s.toFinset := by
  ext j
  simp only [Multiset.mem_toFinset, pad, Multiset.mem_add, Multiset.mem_replicate,
    Finset.mem_insert, and_iff_right (Nat.succ_ne_zero _)]

/-- The centralizer gains precisely the factor for equal new cycles. -/
theorem z_pad {m : ℕ} (t : ℕ) {s : Multiset ℕ} (h : m ∉ s) :
    z (pad m t s) = m ^ t * t.factorial * z s := by
  cases t with
  | zero => simp
  | succ t =>
    have other : ∏ j ∈ s.toFinset, ((pad m (t + 1) s).count j).factorial =
        ∏ j ∈ s.toFinset, (s.count j).factorial := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : m ≠ j := by
        rintro rfl
        exact h (Multiset.mem_toFinset.mp hj)
      rw [pad, Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, zero_add]
    unfold z
    rw [support_pad_succ, Finset.prod_insert (by simpa using h), count_pad _ h, other,
      pad, Multiset.prod_add, Multiset.prod_replicate]
    ring

/-- Deficit in the sum of gcds with `m`. -/
def loss (m : ℕ) (s : Multiset ℕ) : ℕ := m * s.card - gcdSum m s

theorem gcdSum_le_mul {m : ℕ} (hm : 0 < m) (s : Multiset ℕ) :
    gcdSum m s ≤ m * s.card := by
  simpa [gcdSum, Nat.mul_comm] using Multiset.sum_map_le_sum_map (s := s)
    (Nat.gcd m) (fun _ => m) (fun x _ => Nat.gcd_le_left x hm)

theorem loss_add_gcdSum {m : ℕ} (hm : 0 < m) (s : Multiset ℕ) :
    loss m s + gcdSum m s = m * s.card :=
  Nat.sub_add_cancel (gcdSum_le_mul hm s)

@[simp] theorem loss_pad (m t : ℕ) (s : Multiset ℕ) : loss m (pad m t s) = loss m s := by
  unfold loss
  rw [card_pad, Nat.mul_add, gcdSum_pad, Nat.mul_comm t m, Nat.add_sub_add_left]

/-- Every core part contributes at least one unit to the sum of
`x + m - 2 gcd(m,x)`. -/
theorem support {m : ℕ} (hm : 0 < m) {s : Multiset ℕ} (h : m ∉ s)
    (hs : ∀ x ∈ s, 2 ≤ x) :
    s.card + m * s.card ≤ s.sum + 2 * loss m s := by
  have bound : s.card + 2 * gcdSum m s ≤ s.sum + m * s.card := by
    have entry (x : ℕ) (hx : x ∈ s) : 1 + 2 * m.gcd x ≤ x + m := by
      have hne : m ≠ x := by rintro rfl; exact h hx
      have := Nat.gcd_le_left x hm
      have := Nat.gcd_le_right m (lt_of_lt_of_le (by decide : 0 < 2) (hs x hx))
      omega
    simpa [gcdSum, Multiset.sum_map_add, Multiset.sum_map_mul_left, Nat.mul_comm s.card m]
      using Multiset.sum_map_le_sum_map _ _ entry
  have := loss_add_gcdSum hm s
  omega

theorem support_le {m R D : ℕ} (hm : 0 < m) {s : Multiset ℕ} (h : m ∉ s)
    (hs : ∀ x ∈ s, 2 ≤ x) (hv : s.sum ≤ m * s.card + R) (hd : loss m s ≤ D) :
    s.card ≤ R + 2 * D := by
  have := support hm h hs
  omega

end GraphCounting.Wilf.Padding
