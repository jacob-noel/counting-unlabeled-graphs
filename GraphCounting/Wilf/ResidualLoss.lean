module

public import GraphCounting.Wilf.Padding
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Residual slots in equal-cycle padding

The positive residual lengths form a multiset `s` with no copy of `m`.
There are `k` slots in all, so `k - s.card` slots are empty. A vacant
slot contributes no edges or gcd terms. Keeping it out of the multiset
lets the same exponents count both residual and padded types.
-/

@[expose] public section

namespace GraphCounting.Wilf.Padding

variable {m k : ℕ} {s : Multiset ℕ}

/-- Loss against a new cycle of length `m`, including all vacant slots. -/
def slotLoss (m k : ℕ) (s : Multiset ℕ) : ℕ := m * k - gcdSum m s

theorem slotLoss_add_gcdSum (hm : 0 < m) (hk : s.card ≤ k) :
    slotLoss m k s + gcdSum m s = m * k :=
  Nat.sub_add_cancel ((gcdSum_le_mul hm s).trans (Nat.mul_le_mul_left m hk))

@[simp] theorem slotLoss_full (m : ℕ) (s : Multiset ℕ) :
    slotLoss m s.card s = loss m s := rfl

@[simp] theorem slotLoss_pad (m t k : ℕ) (s : Multiset ℕ) :
    slotLoss m (t + k) (pad m t s) = slotLoss m k s := by
  rw [slotLoss, gcdSum_pad, Nat.mul_add, Nat.mul_comm t m, Nat.add_sub_add_left, slotLoss]

private theorem twice_proper_divisor {d n : ℕ} (hd : d ∣ n) (hlt : d < n) :
    2 * d ≤ n := by
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hd (dvd_refl d))
  omega

/-- A residual length pays both a unit of loss and half the reference
length in the symmetric difference `x + m - 2 gcd(m,x)`. -/
private theorem residual_entry (hm : 0 < m) {x : ℕ} (hx : 0 < x) (hne : m ≠ x) :
    2 * m.gcd x ≤ x + (m - 1) ∧ 4 * m.gcd x ≤ 2 * x + m := by
  have left := Nat.gcd_le_left x hm
  have right := Nat.gcd_le_right m hx
  rcases lt_or_eq_of_le left with h | h
  · have := twice_proper_divisor (Nat.gcd_dvd_left m x) h
    omega
  · have := twice_proper_divisor (Nat.gcd_dvd_right m x) (by omega)
    omega

private theorem residual_entries (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s) :
    2 * gcdSum m s ≤ s.sum + (m - 1) * s.card ∧
    4 * gcdSum m s ≤ 2 * s.sum + m * s.card := by
  have entry (x : ℕ) (hx : x ∈ s) :=
    residual_entry hm (hs x hx) (by rintro rfl; exact h hx)
  constructor
  · simpa [gcdSum, Multiset.sum_map_add, Multiset.sum_map_mul_left, Nat.mul_comm s.card (m - 1)]
      using Multiset.sum_map_le_sum_map (s := s) _ _ (fun x hx => (entry x hx).1)
  · simpa [gcdSum, Multiset.sum_map_add, Multiset.sum_map_mul_left, two_mul, Nat.mul_comm s.card m]
      using Multiset.sum_map_le_sum_map (s := s) _ _ (fun x hx => (entry x hx).2)

/-- Equation (2.5). The loss bounds both the degree in the falling-factorial
basis and the size needed to clear the residual denominators. -/
theorem residual_bounds (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m * k) :
    k ≤ 2 * slotLoss m k s ∧ m * k ≤ 4 * slotLoss m k s := by
  obtain ⟨a,b⟩ := residual_entries hm hs h
  have first := a.trans (Nat.add_le_add size (Nat.mul_le_mul_left (m - 1) hk))
  have second := b.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 size) (Nat.mul_le_mul_left m hk))
  have restore : (m - 1) * k + k = m * k := by
    rw [← Nat.succ_mul, show (m - 1).succ = m by omega]
  have := slotLoss_add_gcdSum hm hk
  omega

/-- A gcd with a positive length is at most that length. This includes
singletons, which are allowed by the capped graph count. -/
private theorem gcdSum_le_size (hs : ∀ x ∈ s, 0 < x) (a : ℕ) :
    gcdSum a s ≤ s.sum :=
  Multiset.sum_map_le_sum (Nat.gcd a) fun x hx => Nat.gcd_le_right a (hs x hx)

/-- The clipped total is `mk - B` in §2.2. A vacant slot contributes
zero to this total and the full reference length to the deficit. -/
private def clipped (m : ℕ) (s : Multiset ℕ) := (s.map (fun x => min x m)).sum

private theorem clipped_bound (hm : 0 < m) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m*k) :
    2 * clipped m s + k ≤ 2 * m * k := by
  have entry (x : ℕ) (hx : x ∈ s) : 2 * min x m ≤ x + (m-1) := by
    have : m ≠ x := fun e => h (e.symm ▸ hx)
    omega
  have total : 2 * clipped m s ≤ s.sum + (m-1) * s.card := by
    simpa [clipped, Multiset.sum_map_add, Multiset.sum_map_mul_left,
      Nat.mul_comm s.card (m-1)] using Multiset.sum_map_le_sum_map _ _ entry
  have restore : (m-1)*k + k = m*k := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega]
  have := total.trans (Nat.add_le_add size (Nat.mul_le_mul_left (m-1) hk))
  rw [mul_assoc]
  omega

/-- Each row is bounded by both `k*x` and `k*m`. On deleting the diagonal,
we remove `x`, at least the clipped length of that row. -/
private theorem residual_rows (hs : ∀ x ∈ s, 0 < x) (hk : s.card ≤ k)
    (size : s.sum ≤ m*k) : orderedSum s ≤ clipped m s * k := by
  have row (x : ℕ) (hx : x ∈ s) : gcdSum x s ≤ min x m * k := by
    rcases le_total x m with lo | hi
    · rw [min_eq_left lo]
      exact (gcdSum_le_mul (hs x hx) s).trans (Nat.mul_le_mul_left x hk)
    · rw [min_eq_right hi]
      exact (gcdSum_le_size hs x).trans size
  simpa [orderedSum, clipped, Multiset.sum_map_mul_right] using
    Multiset.sum_map_le_sum_map _ _ row

/-- In the residual type, the ordered gcd matrix counts every edge orbit
at least twice, with an extra diagonal unit for each odd cycle. -/
theorem residual_orbit_bound (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m * k) :
    4 * E s + k ^ 2 ≤ 2 * m * k ^ 2 := by
  have rows := residual_rows hs hk size
  rw [orderedSum_eq] at rows
  unfold E
  nlinarith only [rows, two_mul_H_le s, Nat.mul_le_mul_right k (clipped_bound hm h hk size)]

/-- Off the diagonal the saving is at least `k(k-1)/4`. -/
theorem residual_cross_bound (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m*k) :
    4 * G s + k^2 ≤ 4 * (m * k.choose 2) + k := by
  have rows := residual_rows hs hk size
  rw [orderedSum_eq] at rows
  have diag : clipped m s ≤ s.sum :=
    Multiset.sum_map_le_sum _ fun x _ => min_le_left x m
  cases k with
  | zero => simp at rows ⊢; omega
  | succ k =>
    have choose := Nat.two_mul_choose_two (k+1)
    rw [Nat.succ_sub_one] at choose
    nlinarith only [rows, diag, congrArg (m * ·) choose,
      Nat.mul_le_mul_right k (clipped_bound hm h hk size)]

/-- The orbit exponent on the reference type of `k` cycles of length `m`. -/
def reference (m k : ℕ) : ℕ := m * k.choose 2 + k * (m / 2)

theorem E_pad (m t : ℕ) (s : Multiset ℕ) :
    E (pad m t s) = E s + reference m t + t * gcdSum m s := by
  unfold E reference H
  rw [G_pad, sum_map_pad]
  ring

@[simp] theorem E_equal (m k : ℕ) :
    E (Multiset.replicate k m) = reference m k := by
  simpa [pad] using E_pad m k 0

private theorem twice_choose (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.two_mul_choose_two, Nat.succ_sub_one]
    ring

theorem reference_add (m t k : ℕ) :
    reference m (t + k) = reference m t + reference m k + t * (m * k) := by
  have add := E_pad m t (Multiset.replicate k m)
  rw [pad, ← Multiset.replicate_add, E_equal, E_equal] at add
  simpa [gcdSum, Nat.mul_comm k m, Nat.add_comm (reference m k) (reference m t)] using add

/-- In the ordered sum, every odd cycle contributes one extra diagonal unit. -/
theorem reference_parity (m k : ℕ) :
    2 * reference m k + k * (m % 2) = m * k ^ 2 := by
  calc
    _ = m * (2 * k.choose 2) + k * (2 * (m / 2) + m % 2) := by
      rw [reference]
      ring
    _ = m * k ^ 2 := by
      rw [Nat.div_add_mod, ← twice_choose]
      ring

theorem reference_upper (m k : ℕ) : 2 * reference m k ≤ m * k * k := by
  rw [Nat.mul_assoc, ← sq, ← reference_parity]
  exact Nat.le_add_right _ _

theorem reference_lower (m k : ℕ) : m * k ^ 2 ≤ 2 * reference m k + k := by
  rw [← reference_parity]
  apply Nat.add_le_add_left
  simpa using Nat.mul_le_mul_left k (show m % 2 ≤ 1 by omega)

/-- Lemma 2.2, equation (2.6), with `t = C-k`. Multiplying by four and
moving the actual exponent to the left avoids any truncated loss. -/
theorem residual_loss (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m * k) (t : ℕ) :
    4 * E (pad m t s) + 4 * t * slotLoss m k s + k ^ 2 ≤
      4 * reference m (t + k) + 2 * k := by
  rw [E_pad, reference_add]
  nlinarith only [residual_orbit_bound hm hs h hk size, reference_lower m k,
    congrArg (t * ·) (slotLoss_add_gcdSum hm hk)]

/-- Cross-orbit form of Lemma 2.2. Restore all `t = C-k` copies of
`m`. This retains the stronger linear correction from the off-diagonal
estimate, even with singletons and unoccupied residual slots. -/
theorem residual_cross_loss (hm : 0 < m) (hs : ∀ x ∈ s, 0 < x) (h : m ∉ s)
    (hk : s.card ≤ k) (size : s.sum ≤ m*k) (t : ℕ) :
    4 * G (pad m t s) + 4 * t * slotLoss m k s + k^2 ≤
      4 * (m * (t+k).choose 2) + k := by
  rw [G_pad]
  have add := reference_add m t k
  unfold reference at add
  nlinarith only [residual_cross_bound hm hs h hk size, add,
    congrArg (t * ·) (slotLoss_add_gcdSum hm hk)]

end GraphCounting.Wilf.Padding
