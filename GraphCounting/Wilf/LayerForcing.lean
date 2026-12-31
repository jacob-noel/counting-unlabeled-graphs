module

public import GraphCounting.Wilf.LayerCoverage

/-! # Forcing a complete product layer

The target gcd sum rules out a repeated support, even if the repeated
parts have different multipliers. Cardinality now gives all supports,
and the total size forces all multipliers to be one.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset Markers

variable {n j : ℕ} {s : Multiset ℕ}

namespace Forcing

theorem support_nodup (hs : ∀ x ∈ s, 2 ≤ x) (full : ∀ x ∈ s, (support n x).card = j)
    (hg : G s < P n ^ j) : (s.map (support n)).Nodup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [G_cons] at hg
    rw [Multiset.map_cons, Multiset.nodup_cons]
    refine ⟨?_, ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      (fun y hy => full y (Multiset.mem_cons_of_mem hy)) (by omega)⟩
    intro h
    obtain ⟨y, hy, same⟩ := Multiset.mem_map.mp h
    have hdiv : ∏ p ∈ support n x, p ∣ x.gcd y :=
      Nat.dvd_gcd (support_dvd n x) (by rw [← same]; exact support_dvd n y)
    have hx := hs x (Multiset.mem_cons_self _ _)
    have lo := support_lower n x
    rw [full x (Multiset.mem_cons_self _ _)] at lo
    have pair := lo.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y (by omega)) hdiv)
    have row : x.gcd y ≤ gcdSum x s :=
      Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨y, hy, rfl⟩)
    omega

/-- A support appears exactly once because the number of distinct
supports is already the size of the entire layer. -/
theorem support_complete (hn : 0 < n) (hs : ∀ x ∈ s, 2 ≤ x) (card : s.card = n.choose j)
    (full : ∀ x ∈ s, (support n x).card = j) (hg : G s < P n ^ j) :
    s.map (support n) = ((active n).toFinset.powersetCard j).val := by
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset (support_nodup hs full hg)).mpr
    intro A ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact mem_val.mpr (mem_powersetCard.mpr ⟨inter_subset_left, full x hx⟩)
  · rw [Multiset.card_map, card, Finset.card_val, card_powersetCard,
      List.toFinset_card_of_nodup (active_nodup n), active_length hn]

/-- A pointwise decrease with unchanged total is an identity on every
occurrence, including repeated values. -/
private theorem unchanged {f : ℕ → ℕ} (le : ∀ x ∈ s, f x ≤ x) (eq : (s.map f).sum = s.sum) :
    s.map f = s := by
  have fix : ∀ x ∈ s, f x = id x := by
    intro x hx
    refine (le x hx).eq_of_not_lt fun h => ?_
    have lt := Multiset.sum_lt_sum (g := id) le ⟨x, hx, h⟩
    rw [Multiset.map_id] at lt
    exact lt.ne eq
  exact (Multiset.map_congr rfl fix).trans (Multiset.map_id _)

theorem products_exact (hs : ∀ x ∈ s, 2 ≤ x)
    (full : s.map (support n) = ((active n).toFinset.powersetCard j).val)
    (size : s.sum = (layer j n : Multiset ℕ).sum) : s = (layer j n : Multiset ℕ) := by
  rw [layer_multiset, ← full, Multiset.map_map] at size ⊢
  symm
  apply unchanged _ size.symm
  intro x hx
  have := hs x hx
  exact Nat.le_of_dvd (by omega) (support_dvd n x)

end Forcing

open Forcing

/-- The size, number of parts and two gcd tests uniquely determine either
the pair or triple layer of active primes. -/
theorem force_product_layer (hn : 0 < n) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hs : ∀ x ∈ s, 2 ≤ x) (card : s.card = n.choose j) (size : s.sum = (layer j n).sum)
    (hc : cross s (active n) = cross (layer j n) (active n)) (hg : G s = G (layer j n)) :
    s = (layer j n : Multiset ℕ) := by
  have hsize : s.sum = (layer j n : Multiset ℕ).sum := by simpa using size
  have hcard : s.card = (layer j n : Multiset ℕ).card := by
    rw [Multiset.coe_card, layer_length j hn, card]
  have all := support_card hn hj' hs hsize hcard hc
  have bound := hg.trans_lt (layer_G hn hj hj')
  exact products_exact hs (support_complete hn hs card all bound) hsize

end GraphCounting.Wilf.PrimeSearch
