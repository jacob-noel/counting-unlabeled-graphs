module

public import GraphCounting.Wilf.LayerBatch
import Mathlib.Tactic.Ring

/-! # The full record box

At d active primes the three layers have at most d, d² and d³
parts, each involving at most three factors. A realized split has
at most Q + d + d² + d³ parts. The decoder also visits unrealized
splits, so we use the actual box limit for both sums and counts.
-/

@[expose] public section

namespace GraphCounting.Wilf.Query

open Finset PrimeSearch Markers

variable {d j : ℕ}

theorem lower_card (hd : 0 < d) : (lower d).length ≤ Q d := by
  have h : (lower d).length ≤ P d := by
    simpa [lower] using List.length_filter_le (fun p : ℕ => decide p.Prime) (List.range (P d))
  exact h.trans (interval_spec hd).2.1

theorem parts_card (hd : 0 < d) :
    (allParts d).card ≤ Q d + d + d^2 + d^3 := by
  simp only [allParts, Multiset.card_add, Multiset.coe_card, active_length hd,
    layer_length _ hd]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (lower_card hd) _)
    (Nat.choose_le_pow _ _)) (Nat.choose_le_pow _ _)

private theorem lower_sum (hd : 0 < d) :
    (lower d : Multiset ℕ).sum ≤ Q d^2 := by
  rw [pow_two]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (lower_card hd))
  rw [← Multiset.coe_card, ← smul_eq_mul]
  apply Multiset.sum_le_card_nsmul
  intro p hp
  exact ((mem_lower d p).mp hp).2.le.trans (interval_spec hd).2.1

private theorem active_sum (hd : 0 < d) :
    (active d : Multiset ℕ).sum ≤ d * Q d := by
  have h : (active d : Multiset ℕ).card = d := active_length hd
  refine le_trans ?_ (Nat.mul_le_mul_right _ h.le)
  rw [← smul_eq_mul]
  apply Multiset.sum_le_card_nsmul
  intro p hp
  exact ((mem_active d p).mp hp).2.2

private theorem layer_sum (hd : 0 < d) (j : ℕ) :
    (layer j d : Multiset ℕ).sum ≤ d^j * Q d^j := by
  have h : (layer j d : Multiset ℕ).card ≤ d^j := by
    rw [Multiset.coe_card, layer_length _ hd]
    exact Nat.choose_le_pow _ _
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [← smul_eq_mul]
  apply Multiset.sum_le_card_nsmul
  intro x hx
  rw [layer_multiset] at hx
  obtain ⟨A, hA, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨sub, hc⟩ := mem_powersetCard.mp (mem_val.mp hA)
  simpa [hc] using (Forcing.product_bounds sub).2

theorem parts_sum (hd : 0 < d) :
    (allParts d).sum ≤ Q d^2 + d * Q d + d^2 * Q d^2 + d^3 * Q d^3 := by
  simp only [allParts, Multiset.sum_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (lower_sum hd) (active_sum hd))
    (layer_sum hd 2)) (layer_sum hd 3)

def primeConstant : ℕ := 4000000
def volumeConstant := primeConstant^2 + primeConstant + primeConstant^2 + primeConstant^3

private theorem product_bound (hd : 0 < d) {a b : ℕ} (h : a + 16*b ≤ 51) :
    d^a * Q d^b ≤ primeConstant^b * d^51 := by
  calc
    _ ≤ d^a * (primeConstant * d^16)^b :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Q_bound hd) _)
    _ = primeConstant^b * d^(a+16*b) := by rw [mul_pow, ← pow_mul, pow_add, mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd h)

theorem parts_bound (hd : 0 < d) : (allParts d).sum ≤ volumeConstant * d^51 := by
  apply (parts_sum hd).trans
  rw [volumeConstant, add_mul, add_mul, add_mul]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_)
    (product_bound hd (by decide))) (product_bound hd (by decide))
  · simpa using product_bound hd (a := 0) (b := 2) (by decide)
  · simpa using product_bound hd (a := 1) (b := 1) (by decide)

/-- The leading 2 in classBound must also be covered at tiny orders. -/
def boxConstant := volumeConstant^2 + 2

def boxBound (d : ℕ) := boxConstant * d^102

theorem two_le_box (hd : 0 < d) : 2 ≤ boxBound d :=
  (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hd))

theorem entry_le_box (hd : 0 < d) {a : ℕ} (ha : a < limit d) : a ≤ boxBound d := by
  apply (Nat.le_of_lt_succ ha).trans
  apply (Nat.pow_le_pow_left (parts_bound hd) 2).trans
  rw [mul_pow, ← pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem classBound_le {ι : Type} [Fintype ι] {S : ι → ℕ} (hd : 0 < d)
    (h : ∀ i, S i ≤ boxBound d) : classBound S ≤ boxBound d := by
  have hm := (Capped.greatest_spec (List.cons_ne_nil 2 ((univ : Finset ι).toList.map S))).1
  rcases List.mem_cons.mp hm with e | e
  · exact e.le.trans (two_le_box hd)
  obtain ⟨i, _, eq⟩ := List.mem_map.mp e
  exact eq.ge.trans (h i)

end GraphCounting.Wilf.Query
