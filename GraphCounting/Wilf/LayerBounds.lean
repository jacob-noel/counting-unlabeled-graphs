module

public import GraphCounting.Wilf.PrimeRounding
import Mathlib.Tactic.Ring

/-! # Size and separation inequalities for the product layers

At most a cubic number of parts is used. Even their total size cannot
accommodate an extra active prime on one part. Likewise the entire
target gcd sum cannot pay for two occurrences of the same support.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

namespace Forcing

variable {n j k : ℕ} {A : Finset ℕ}

theorem active_range {p : ℕ} (h : p ∈ (active n).toFinset) : P n ≤ p ∧ p ≤ Q n := by
  rw [active_finset] at h
  exact mem_Icc.mp (mem_filter.mp h).1

theorem product_bounds (h : A ⊆ (active n).toFinset) :
    P n ^ A.card ≤ ∏ p ∈ A, p ∧ (∏ p ∈ A, p) ≤ Q n ^ A.card := by
  constructor
  · simpa using prod_le_prod (s := A) (f := fun _ => P n) (g := id)
      fun _ hp => (active_range (h hp)).1
  · simpa using prod_le_prod (s := A) (f := id) (g := fun _ => Q n)
      fun _ hp => (active_range (h hp)).2

theorem product_room (hn : 0 < n) (hj : j ≤ 3) (hk : k ≤ n ^ 6) :
    k * Q n ^ j < P n ^ (j + 1) := by
  apply lt_of_le_of_lt _ (Rounding.error_small hn (s := j+1) (by omega) (by omega)
    (show k ≤ 3*n^6 by omega))
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Missing a single active-prime incidence loses more than all possible
variation in the other primes, even after paying the nonincidence terms. -/
theorem incidence_room (hn : 0 < n) (hj : j ≤ 3) (hk : k ≤ n ^ 3) :
    k * n + k * j * (Q n - P n) < P n := by
  let count := max (k*n) (k*j)
  have size : count ≤ 3*n^6 := by
    have h₁ := (Nat.mul_le_mul_right n hk).trans (show n^3 * n ≤ n^6 by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hn (by decide))
    have h₂ := Nat.mul_le_mul hj (hk.trans (Nat.pow_le_pow_right hn (by decide : 3 ≤ 6)))
    rw [Nat.mul_comm j k] at h₂
    unfold count
    omega
  have h := Rounding.error_small hn (s := 1) (by decide) (by decide) size
  rw [Rounding.error, pow_one, pow_one, Nat.sub_self, pow_zero, Nat.mul_add, Nat.mul_one] at h
  rw [Nat.add_comm]
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
    (le_max_left _ _)) h

theorem layer_card (hn : 0 < n) (hj : j ≤ 3) :
    (layer j n : Multiset ℕ).card ≤ n ^ 3 := by
  rw [Multiset.coe_card, layer_length _ hn]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn hj)

theorem layer_sum (hn : 0 < n) (hj : j ≤ 3) :
    (layer j n : Multiset ℕ).sum < P n ^ (j+1) := by
  have hk := (layer_card hn hj).trans (Nat.pow_le_pow_right hn (by decide : 3 ≤ 6))
  apply lt_of_le_of_lt _ (product_room hn hj hk)
  rw [← smul_eq_mul]
  apply Multiset.sum_le_card_nsmul
  intro x hx
  rw [layer_multiset] at hx
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨h, hc⟩ := mem_powersetCard.mp (mem_val.mp hs)
  simpa [hc] using (product_bounds h).2

/-- Two distinct layer elements share at most `j-1` factors. -/
theorem layer_pair {x y : ℕ} (hn : 0 < n) (hx : x ∈ (layer j n : Multiset ℕ))
    (hy : y ∈ (layer j n : Multiset ℕ)) (hne : x ≠ y) :
    x.gcd y ≤ Q n ^ (j - 1) := by
  rw [layer_multiset] at hx hy
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
  obtain ⟨hs', hsc⟩ := mem_powersetCard.mp (mem_val.mp hs)
  obtain ⟨ht', htc⟩ := mem_powersetCard.mp (mem_val.mp ht)
  have hcard : (s ∩ t).card < j := by
    by_contra! h
    have es := eq_of_subset_of_card_le (inter_subset_left (s₁ := s) (s₂ := t)) (hsc.trans_le h)
    have et := eq_of_subset_of_card_le (inter_subset_right (s₁ := s) (s₂ := t)) (htc.trans_le h)
    exact hne (by rw [es.symm.trans et])
  rw [gcd_product hs' ht']
  exact (product_bounds (inter_subset_left.trans hs')).2.trans
    (Nat.pow_le_pow_right (interval_spec hn).2.2.2.1.pos (by omega))

private theorem G_le_square {s : Multiset ℕ} {b : ℕ} (hs : s.Nodup)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.gcd x y ≤ b) : G s ≤ s.card ^ 2 * b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    obtain ⟨hne, hs'⟩ := Multiset.nodup_cons.mp hs
    have prev := ih hs' fun y hy z hz =>
      h y (Multiset.mem_cons_of_mem hy) z (Multiset.mem_cons_of_mem hz)
    have row : gcdSum x s ≤ s.card * b := by
      rw [gcdSum, ← smul_eq_mul, ← Multiset.card_map (Nat.gcd x) s]
      apply Multiset.sum_le_card_nsmul
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
      exact h x (Multiset.mem_cons_self _ _) y (Multiset.mem_cons_of_mem hy)
        (by rintro rfl; contradiction)
    rw [G_cons, Multiset.card_cons]
    calc
      _ ≤ s.card ^ 2 * b + s.card * b := Nat.add_le_add prev row
      _ ≤ s.card ^ 2 * b + s.card * b + (s.card * b + b) := Nat.le_add_right _ _
      _ = _ := by ring

theorem layer_G (hn : 0 < n) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    G (layer j n) < P n ^ j := by
  have nodup : (layer j n : Multiset ℕ).Nodup := layer_nodup j n
  have hk : (layer j n : Multiset ℕ).card ^ 2 ≤ n ^ 6 := by
    rw [show 6 = 3 * 2 by decide, pow_mul]
    exact Nat.pow_le_pow_left (layer_card hn hj') _
  apply lt_of_le_of_lt (G_le_square nodup (fun _ hx _ hy => layer_pair hn hx hy))
  simpa only [Nat.sub_add_cancel hj] using product_room hn (show j-1 ≤ 3 by omega) hk

end Forcing
end GraphCounting.Wilf.PrimeSearch
