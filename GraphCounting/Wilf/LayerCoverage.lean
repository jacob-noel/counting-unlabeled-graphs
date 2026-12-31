module

public import GraphCounting.Wilf.LayerBounds

/-! # Forcing the number of active prime factors

Each part can involve at most `j` active primes, by the total size bound.
The cross statistic against the active primes reaches the target only
when every part attains that maximum.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch.Forcing

open Finset Markers

variable {n j x : ℕ} {s : Multiset ℕ}

/-- Distinct active primes dividing one part. -/
def support (n x : ℕ) : Finset ℕ := (active n).toFinset ∩ x.primeFactors

theorem support_product {A : Finset ℕ} (ha : A ⊆ (active n).toFinset) :
    support n (∏ p ∈ A, p) = A := by
  rw [support, support_eq ha, inter_eq_right.mpr ha]

theorem support_dvd (n x : ℕ) : ∏ p ∈ support n x, p ∣ x := by
  apply dvd_trans _ (Nat.prod_primeFactors_dvd x)
  exact prod_dvd_prod_of_subset _ _ _ inter_subset_right

theorem support_lower (n x : ℕ) :
    P n ^ (support n x).card ≤ ∏ p ∈ support n x, p :=
  (product_bounds (show support n x ⊆ (active n).toFinset from inter_subset_left)).1

theorem support_card_le (hn : 0 < n) (hj : j ≤ 3) (hx : 0 < x)
    (hsize : x ≤ (layer j n : Multiset ℕ).sum) : (support n x).card ≤ j := by
  by_contra! h
  have hp := (interval_spec hn).2.2.1.pos
  exact (layer_sum hn hj).not_ge ((Nat.pow_le_pow_right hp h).trans
    ((support_lower n x).trans ((Nat.le_of_dvd hx (support_dvd n x)).trans hsize)))

/-- Every hit contributes its prime, every miss contributes one. -/
theorem active_row (hn : 0 < n) (hx : 0 < x) :
    (support n x).card * P n ≤ gcdSum x (active n) ∧
    gcdSum x (active n) ≤ n + (support n x).card * Q n := by
  let A := (active n).toFinset
  let U := support n x
  have card : A.card = n := (List.toFinset_card_of_nodup (active_nodup n)).trans (active_length hn)
  have sub : U ⊆ A := inter_subset_left
  have hsum : gcdSum x (active n) = ∑ p ∈ A, x.gcd p := by
    change _ = (A.val.map (Nat.gcd x)).sum
    rw [show A.val = (active n : Multiset ℕ) by
      unfold A; rw [List.toFinset_val, (active_nodup n).dedup]]
    rfl
  have hits : ∑ p ∈ U, x.gcd p = ∑ p ∈ U, p := by
    refine sum_congr rfl fun p hp => ?_
    exact Nat.gcd_eq_right (Nat.mem_primeFactors.mp (mem_inter.mp hp).2).2.1
  have misses : ∑ p ∈ A \ U, x.gcd p = (A \ U).card := by
    calc
      _ = ∑ _p ∈ A \ U, 1 := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨ha, hu⟩ := mem_sdiff.mp hp
        have prime := active_prime ha
        have hd : ¬p ∣ x := fun hd => hu (mem_inter.mpr ⟨ha,
          (Nat.mem_primeFactors_of_ne_zero hx.ne').mpr ⟨prime, hd⟩⟩)
        exact (prime.coprime_iff_not_dvd.mpr hd).symm.gcd_eq_one
      _ = _ := by simp
  rw [hsum, ← sum_sdiff sub, hits, misses]
  have lo : U.card * P n ≤ ∑ p ∈ U, p := by
    simpa using sum_le_sum (s := U) (f := fun _ => P n) (g := id)
      fun _ hp => (active_range (sub hp)).1
  have hi : ∑ p ∈ U, p ≤ U.card * Q n := by
    simpa using sum_le_sum (s := U) (f := id) (g := fun _ => Q n)
      fun _ hp => (active_range (sub hp)).2
  exact ⟨lo.trans (Nat.le_add_left _ _), Nat.add_le_add
    ((card_le_card sdiff_subset).trans_eq card) hi⟩

/-- The model layer has exactly `j` hits in every row. -/
theorem target_cross (hn : 0 < n) (j : ℕ) :
    (layer j n : Multiset ℕ).card * j * P n ≤ cross (layer j n) (active n) := by
  have row : ∀ y ∈ (layer j n : Multiset ℕ), j * P n ≤ gcdSum y (active n) := by
    intro y hy
    rw [layer_multiset] at hy
    obtain ⟨A, ha, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨sub, hcard⟩ := mem_powersetCard.mp (mem_val.mp ha)
    have b := (active_row hn (Nat.pos_of_ne_zero (product_squarefree sub).ne_zero)).1
    rwa [support_product sub, hcard] at b
  rw [Nat.mul_assoc, ← smul_eq_mul, cross, ← Multiset.card_map (fun y => gcdSum y (active n))]
  apply Multiset.card_nsmul_le_sum
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  exact row y hy

private theorem cross_upper (hn : 0 < n) (hs : ∀ x ∈ s, 2 ≤ x) :
    cross s (active n) ≤ s.card * n + (s.map fun x => (support n x).card).sum * Q n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have := (active_row hn (by omega : 0 < x)).2
    have := ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)
    rw [cross_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.succ_mul,
      Nat.add_mul]
    omega

private theorem no_shortfall {k u : ℕ} (hn : 0 < n) (hj : j ≤ 3) (hk : k ≤ n^3)
    (h : k*j*P n ≤ k*n + u*Q n) : k*j ≤ u := by
  by_contra! hu
  have h₁ := Nat.mul_le_mul_right (Q n) (show u+1 ≤ k*j from hu)
  rw [Nat.succ_mul] at h₁
  have hpq := (interval_spec hn).2.1
  have eq : k*j*P n + k*j*(Q n-P n) = k*j*Q n := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hpq]
  have := incidence_room hn hj hk
  omega

/-- No part can be missing even one active prime. -/
theorem support_card (hn : 0 < n) (hj : j ≤ 3) (hs : ∀ x ∈ s, 2 ≤ x)
    (size : s.sum = (layer j n : Multiset ℕ).sum)
    (card : s.card = (layer j n : Multiset ℕ).card)
    (hc : cross s (active n) = cross (layer j n) (active n)) :
    ∀ x ∈ s, (support n x).card = j := by
  have bound : ∀ x ∈ s, (support n x).card ≤ j := by
    intro x hx
    have := hs x hx
    exact support_card_le hn hj (by omega) ((Multiset.le_sum_of_mem hx).trans_eq size)
  have lo := target_cross hn j
  rw [← hc, ← card] at lo
  have total := no_shortfall hn hj (card.trans_le (layer_card hn hj))
    (lo.trans (cross_upper hn hs))
  intro x hx
  refine (bound x hx).eq_of_not_lt ?_
  intro h
  have lt := Multiset.sum_lt_sum (s := s) (f := fun x => (support n x).card) (g := fun _ => j)
    bound ⟨x, hx, h⟩
  exact total.not_gt (by simpa using lt)

end GraphCounting.Wilf.PrimeSearch.Forcing
