module

public import GraphCounting.Wilf.LayerStats
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing the two prime classes

Minimum total gcd gives distinct least prime factors. Their sum is
bounded above by the sum of the parts and below by the sum of the first
primes. Equality identifies every part. Applying the same argument to
the lower class then fixes the split.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

variable {s t : Multiset ℕ} {a : ℕ}

theorem gcdSum_lower (ha : 0 < a) (s : Multiset ℕ) : s.card ≤ gcdSum a s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, gcdSum_cons]
    have := Nat.gcd_pos_of_pos_left b ha
    omega

private theorem choose_two_succ (n : ℕ) : (n+1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

theorem G_lower (hs : ∀ x ∈ s, 2 ≤ x) : s.card.choose 2 ≤ G s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [G_cons, Multiset.card_cons, choose_two_succ]
    have ha := hs a (Multiset.mem_cons_self _ _)
    exact Nat.add_le_add (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
      (gcdSum_lower (by omega) s)

private theorem gcdSum_minimal (ha : 0 < a) (h : gcdSum a s = s.card) :
    ∀ b ∈ s, a.gcd b = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, gcdSum_cons] at h
    have := Nat.gcd_pos_of_pos_left b ha
    have := gcdSum_lower ha s
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih (by omega) x hx

/-- Two parts sharing their least prime factor would cost an extra unit
in the gcd sum. The conclusion excludes repeated parts as well. -/
theorem distinct_factors (hs : ∀ x ∈ s, 2 ≤ x) (h : G s = s.card.choose 2) :
    (s.map Nat.minFac).Nodup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have good : ∀ x ∈ s, 2 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have := G_lower good
    have := gcdSum_lower (by omega : 0 < a) s
    rw [G_cons, Multiset.card_cons, choose_two_succ] at h
    rw [Multiset.map_cons, Multiset.nodup_cons]
    refine ⟨?_, ih good (by omega)⟩
    intro mem
    obtain ⟨b, hb, eq⟩ := Multiset.mem_map.mp mem
    have div : a.minFac ∣ b := eq ▸ Nat.minFac_dvd b
    have both := Nat.dvd_gcd (Nat.minFac_dvd a) div
    rw [gcdSum_minimal (by omega : 0 < a) (by omega : gcdSum a s = s.card) b hb] at both
    exact (Nat.minFac_prime (by omega : a ≠ 1)).not_dvd_one both

private theorem factor_sum (hs : ∀ x ∈ s, 2 ≤ x) :
    (s.map Nat.minFac).sum ≤ s.sum ∧
      ((s.map Nat.minFac).sum = s.sum → s.map Nat.minFac = s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have le := Nat.minFac_le (by omega : 0 < a)
    obtain ⟨bound, eq⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    refine ⟨Nat.add_le_add le bound, fun h => ?_⟩
    rw [eq (by omega), show a.minFac = a by omega]

/-- Among equally many distinct primes the initial segment uniquely
minimizes the sum, by exchanging the missing and surplus primes. -/
private theorem initial_minimum {S T : Finset ℕ} {R : ℕ}
    (primes : ∀ p ∈ S, p.Prime) (initial : ∀ p, p ∈ T ↔ p.Prime ∧ p < R)
    (count : S.card = T.card) (bound : ∑ p ∈ S, p ≤ ∑ p ∈ T, p) : S = T := by
  suffices T ⊆ S from (eq_of_subset_of_card_le this count.le).symm
  by_contra miss
  have low : ∑ p ∈ T \ S, p < ∑ _ ∈ T \ S, R :=
    sum_lt_sum_of_nonempty (sdiff_nonempty.mpr miss) fun p hp =>
      ((initial p).mp (mem_sdiff.mp hp).1).2
  have high : ∑ _ ∈ S \ T, R ≤ ∑ p ∈ S \ T, p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨mem, nonmem⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun lt => nonmem ((initial p).mpr ⟨primes p mem, lt⟩)
  rw [sum_const, card_sdiff_comm count.symm] at low
  rw [sum_const] at high
  rw [← sum_inter_add_sum_sdiff S T, ← sum_inter_add_sum_sdiff T S, inter_comm T S] at bound
  omega

private theorem sum_finset (h : s.Nodup) : ∑ p ∈ s.toFinset, p = s.sum := by
  change (s.toFinset.val.map id).sum = s.sum
  rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h]

/-- Combining the two extremal arguments fixes a whole class of parts. -/
theorem force_initial {R : ℕ} (hs : ∀ x ∈ s, 2 ≤ x)
    (distinct : (s.map Nat.minFac).Nodup)
    (ht : t.Nodup) (initial : ∀ p, p ∈ t ↔ p.Prime ∧ p < R)
    (count : s.card = t.card) (bound : s.sum ≤ t.sum) : s = t := by
  have primes : ∀ p ∈ (s.map Nat.minFac).toFinset, p.Prime := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hp)
    have := hs x hx
    exact Nat.minFac_prime (by omega)
  obtain ⟨le, fixed⟩ := factor_sum hs
  have eq : (s.map Nat.minFac).toFinset = t.toFinset := by
    apply initial_minimum primes (R := R)
    · exact fun p => Multiset.mem_toFinset.trans (initial p)
    · rwa [Multiset.toFinset_card_of_nodup distinct, Multiset.toFinset_card_of_nodup ht,
        Multiset.card_map]
    · rw [sum_finset distinct, sum_finset ht]
      exact le.trans bound
  have mapped : s.map Nat.minFac = t := by
    rw [distinct.ext ht]
    intro p
    rw [← Multiset.mem_toFinset, eq, Multiset.mem_toFinset]
  have hsum := congrArg Multiset.sum mapped
  exact (fixed (by omega)).symm.trans mapped

theorem mem_lower (n p : ℕ) : p ∈ lower n ↔ p.Prime ∧ p < P n := by
  simp [lower, and_comm]

theorem mem_active (n p : ℕ) : p ∈ active n ↔ p.Prime ∧ P n ≤ p ∧ p ≤ Q n := by
  rw [← List.mem_toFinset, active_finset, mem_filter, mem_Icc, and_comm]

theorem combined_nodup (n : ℕ) :
    ((lower n : Multiset ℕ) + (active n : Multiset ℕ)).Nodup := by
  rw [Multiset.nodup_add]
  refine ⟨Multiset.coe_nodup.mpr (lower_nodup n), Multiset.coe_nodup.mpr (active_nodup n),
    Multiset.disjoint_left.mpr ?_⟩
  intro p hp ha
  exact ((mem_lower n p).mp hp).2.not_ge ((mem_active n p).mp ha).2.1

theorem combined_initial {n : ℕ} (hn : 0 < n) (p : ℕ) :
    p ∈ (lower n : Multiset ℕ) + (active n : Multiset ℕ) ↔ p.Prime ∧ p < Q n + 1 := by
  rw [Multiset.mem_add, Multiset.mem_coe, Multiset.mem_coe, mem_lower, mem_active]
  have pq := (interval_spec hn).2.1
  constructor
  · rintro (⟨hp, lt⟩ | ⟨hp, _, le⟩) <;> exact ⟨hp, by omega⟩
  · rintro ⟨hp, h⟩
    by_cases lt : p < P n
    · exact Or.inl ⟨hp, lt⟩
    · exact Or.inr ⟨hp, by omega, by omega⟩

/-- The two prescribed sizes and sums, with the minimum gcd sum on
their union, determine the entire prime data. -/
theorem force_prime_layers {n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ s, 2 ≤ p) (ht : ∀ p ∈ t, 2 ≤ p)
    (cs : s.card = (lower n).length) (ct : t.card = n)
    (ss : s.sum = (lower n).sum) (st : t.sum = (active n).sum)
    (minimum : G (s+t) = (s.card+t.card).choose 2) :
    s = (lower n : Multiset ℕ) ∧ t = (active n : Multiset ℕ) := by
  have both : ∀ p ∈ s+t, 2 ≤ p := fun p hp =>
    (Multiset.mem_add.mp hp).elim (hs p) (ht p)
  have simple := distinct_factors both (by rwa [Multiset.card_add])
  have all := force_initial both simple (combined_nodup n) (combined_initial hn)
    (by simp [cs, ct, active_length hn]) (by simp [ss, st])
  rw [Multiset.map_add, Multiset.nodup_add] at simple
  have first := force_initial hs simple.1 (Multiset.coe_nodup.mpr (lower_nodup n))
    (R := P n) (mem_lower n) cs (by simp [ss])
  rw [first] at all
  exact ⟨first, add_left_cancel all⟩

private theorem row_primes (ha : a.Prime) (hs : ∀ p ∈ s, p.Prime) (h : a ∉ s) :
    gcdSum a s = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.mem_cons, not_or] at h
    have coprime := (Nat.coprime_primes ha (hs p (Multiset.mem_cons_self _ _))).mpr h.1
    rw [gcdSum_cons, coprime.gcd_eq_one,
      ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) h.2, Multiset.card_cons, add_comm]

theorem G_primes (hs : ∀ p ∈ s, p.Prime) (h : s.Nodup) : G s = s.card.choose 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hs p (Multiset.mem_cons_self _ _)
    have rest : ∀ q ∈ s, q.Prime := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.nodup_cons] at h
    rw [G_cons, ih rest h.2, row_primes hp rest h.1, Multiset.card_cons, choose_two_succ]

theorem combined_minimum {n : ℕ} (hn : 0 < n) :
    G ((lower n : Multiset ℕ) + (active n : Multiset ℕ)) =
      ((lower n).length + n).choose 2 := by
  rw [G_primes (fun p hp => ((combined_initial hn p).mp hp).1) (combined_nodup n)]
  simp [active_length hn]

end GraphCounting.Wilf.PrimeSearch
