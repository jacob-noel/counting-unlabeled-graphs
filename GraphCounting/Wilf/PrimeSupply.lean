module

public import GraphCounting.Wilf.PrimeCount
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # Averaging the prime count over dyadic intervals

The central-binomial estimate of §4.1 supplies the primes in §5. A
bound on the total count suffices, since the search tests every dyadic
interval from the lower cutoff up to the final limit.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Finset

namespace PrimeSupply

/-- An integer form of the logarithmic estimate, with an upper bound
on the bit length and the desired number of primes as parameters. -/
theorem count {y b k : ℕ} (hy : 0 < y) (bits : 2*y ≤ 2^b)
    (room : b * (2+k) < 2*y) : k < (2*y).primesLE.card := by
  obtain ⟨low,high⟩ := PrimeCount.central y hy
  by_contra! few
  have square : 2*y+1 ≤ (2*y)^2 := by nlinarith
  apply lt_irrefl (2^(2*y) : ℕ)
  calc
    _ ≤ _ := low
    _ ≤ (2*y)^2 * (2*y)^k :=
      Nat.mul_le_mul square (high.trans (Nat.pow_le_pow_right (by omega) few))
    _ ≤ (2^b)^(2+k) := by rw [← pow_add]; exact Nat.pow_le_pow_left bits _
    _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) room

private theorem split (Y : ℕ) :
    (2*Y).primesLE.card ≤ Y.primesLE.card + ((Ioc Y (2*Y)).filter Nat.Prime).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp hp
  rcases le_or_gt p Y with le | gt
  · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨le,prime⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,bound⟩,prime⟩)

/-- If every band contained at most k primes, the first t bands together
would contain at most tk primes. -/
theorem band {x t k : ℕ} (many : x + t*k < (x * 2^t).primesLE.card) :
    ∃ i < t, let y := x * 2^i; k < ((Ioc y (2*y)).filter Nat.Prime).card := by
  induction t with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, mul_one] at many
    rw [Nat.primesLE_eq_filter_Ioc_zero] at many
    have le := card_filter_le (Ioc 0 x) Nat.Prime
    rw [Nat.card_Ioc, Nat.sub_zero] at le
    exact False.elim ((Nat.not_lt_of_ge le) many)
  | succ t ih =>
    by_cases enough : x + t*k < (x * 2^t).primesLE.card
    · obtain ⟨i,lt,h⟩ := ih enough
      exact ⟨i,Nat.lt_succ_of_lt lt,h⟩
    · refine ⟨t,Nat.lt_succ_self _,?_⟩
      rw [pow_succ',mul_left_comm x, Nat.succ_mul] at many
      have := split (x*2^t)
      dsimp
      omega

end PrimeSupply

/-- The whole dyadic family contains a band with more than k primes.
No lower bound on any particular interval is required. -/
theorem prime_supply {x t k b : ℕ} (hx : 0 < x) (bits : 2*(x*2^t) ≤ 2^b)
    (room : b * (2 + (2*x + t*k)) < 2*(x*2^t)) :
    ∃ i < t, let y := 2*x * 2^i; k < ((Ioc y (2*y)).filter Nat.Prime).card := by
  apply PrimeSupply.band
  rw [mul_assoc]
  exact PrimeSupply.count (Nat.mul_pos hx (by positivity)) bits room

end GraphCounting.Wilf
