module

public import GraphCounting.Wilf.PrimeSupply
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max

/-! # Consecutive primes in a short interval

Divide a dyadic interval into `D` subintervals by integer division.
A large fibre of this map yields consecutive primes, because its
intersection with the set of primes contains every prime between any
two of its members. Trim only the upper end of the fibre.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Finset

namespace PrimeSupply

private theorem first_k {k : ℕ} (hk : 0 < k) (S : Finset ℕ) (h : k ≤ S.card) :
    ∃ q ∈ S, (S.filter (· ≤ q)).card = k := by
  have pos : S.Nonempty := card_pos.mp (hk.trans_le h)
  rcases h.eq_or_lt with he | hl
  · refine ⟨S.max' pos, S.max'_mem pos, ?_⟩
    rw [filter_true_of_mem (fun x hx => S.le_max' x hx)]
    exact he.symm
  · have less : (S.erase (S.max' pos)).card = S.card - 1 := card_erase_of_mem (S.max'_mem pos)
    obtain ⟨q, hq, eq⟩ := first_k hk (S.erase (S.max' pos)) (by omega)
    have hq' := S.lt_max'_of_mem_erase_max' pos hq
    refine ⟨q, (mem_erase.mp hq).2, ?_⟩
    have same : S.filter (· ≤ q) = (S.erase (S.max' pos)).filter (· ≤ q) := by
      ext x
      simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨hx,hx'⟩ => ⟨⟨(hx'.trans_lt hq').ne, hx⟩, hx'⟩,
        fun ⟨⟨_,hx⟩,hx'⟩ => ⟨hx,hx'⟩⟩
    rw [same, eq]
termination_by S.card
decreasing_by omega

private def bucket (D Y p : ℕ) : ℕ := (2*Y-p)*D/Y

variable {D Y p q : ℕ}

private theorem bucket_anti (D Y : ℕ) (hpq : p ≤ q) : bucket D Y q ≤ bucket D Y p :=
  Nat.div_le_div_right (Nat.mul_le_mul_right D (Nat.sub_le_sub_left hpq _))

private theorem bucket_lt (hD : 0 < D) (hY : 0 < Y) (hp : Y < p) :
    bucket D Y p < D := by
  rw [bucket, Nat.div_lt_iff_lt_mul hY, Nat.mul_comm D]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hD

private theorem diameter (hY : 0 < Y) (hq : q ≤ 2*Y)
    (he : bucket D Y p = bucket D Y q) : D*(q-p) < Y := by
  have hi := Nat.lt_mul_div_succ ((2*Y-p)*D) hY
  unfold bucket at he
  rw [he, Nat.mul_succ] at hi
  have low := Nat.mul_div_le ((2*Y-q)*D) Y
  have span : (2*Y-p)*D < (2*Y-q)*D + Y := by omega
  rw [Nat.sub_mul, Nat.sub_mul] at span
  rw [Nat.mul_comm D, Nat.sub_mul]
  have := Nat.mul_le_mul_right D hq
  omega

end PrimeSupply

open PrimeSupply

/-- A block of exactly `k` consecutive primes, with both endpoints
prime and relative width at most `1/D`. -/
theorem short_prime_interval_of_supply {k D Y : ℕ} (hk : 0 < k) (hD : 0 < D) (hy : 0 < Y)
    (supply : k*D < ((Ioc Y (2*Y)).filter Nat.Prime).card) :
    ∃ P Q : ℕ, Y < P ∧ P ≤ Q ∧ Q ≤ 2*Y ∧ P.Prime ∧ Q.Prime ∧
      D*(Q-P) ≤ P ∧ ((Icc P Q).filter Nat.Prime).card = k := by
  let A := (Ioc Y (2*Y)).filter Nat.Prime
  have maps : ∀ p ∈ A, bucket D Y p ∈ range D := by
    intro p hp
    exact mem_range.mpr (bucket_lt hD hy (mem_Ioc.mp (mem_filter.mp hp).1).1)
  have plenty : (range D).card * k < A.card := by
    rw [card_range, Nat.mul_comm]
    exact supply
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps plenty
  let S := A.filter fun p => bucket D Y p = j
  have pos : S.Nonempty := card_pos.mp (hk.trans hj)
  let P := S.min' pos
  obtain ⟨Q, hQ, count⟩ := first_k hk S hj.le
  have pq : P ≤ Q := S.min'_le Q hQ
  obtain ⟨hp, bp⟩ := mem_filter.mp (S.min'_mem pos)
  obtain ⟨hq, bq⟩ := mem_filter.mp hQ
  obtain ⟨ip, pp⟩ := mem_filter.mp hp
  obtain ⟨iq, qp⟩ := mem_filter.mp hq
  have lo : Y < P := (mem_Ioc.mp ip).1
  have hi : Q ≤ 2*Y := (mem_Ioc.mp iq).2
  refine ⟨P, Q, lo, pq, hi, pp, qp, (diameter hy hi (bp.trans bq.symm)).le.trans lo.le, ?_⟩
  have same : (Icc P Q).filter Nat.Prime = S.filter (· ≤ Q) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ix, xp⟩ := mem_filter.mp hx
      obtain ⟨px, xq⟩ := mem_Icc.mp ix
      have bx : bucket D Y x = j :=
        le_antisymm ((bucket_anti D Y px).trans bp.le) (bq.ge.trans (bucket_anti D Y xq))
      have ax : x ∈ A := mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo.trans_le px, xq.trans hi⟩, xp⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ax, bx⟩, xq⟩
    · intro hx
      obtain ⟨sx, xq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨S.min'_le x sx, xq⟩,
        (mem_filter.mp (mem_filter.mp sx).1).2⟩
  rw [same, count]

/-- Among the t dyadic intervals, find a narrow piece with at least k
primes and take its first k primes, as in §5. -/
theorem short_prime_interval {k D x t b : ℕ} (hk : 0 < k) (hD : 0 < D) (hx : 0 < x)
    (bits : 2*(x*2^t) ≤ 2^b)
    (room : b * (2 + (2*x + t*(k*D))) < 2*(x*2^t)) :
    ∃ i < t, let Y := 2*x * 2^i
      ∃ P Q : ℕ, Y < P ∧ P ≤ Q ∧ Q ≤ 2*Y ∧ P.Prime ∧ Q.Prime ∧
        D*(Q-P) ≤ P ∧ ((Icc P Q).filter Nat.Prime).card = k := by
  obtain ⟨i, hi, many⟩ := prime_supply hx bits room
  exact ⟨i, hi, short_prime_interval_of_supply hk hD (by positivity) many⟩

end GraphCounting.Wilf
