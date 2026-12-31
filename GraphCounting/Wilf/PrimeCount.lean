module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # An elementary search bound for the two marker primes

The central binomial coefficient gives the integer form of the prime
count estimate of §4.1. For Y = 2x² the lower bound already forces more
than x primes, so a search above x need only cover this interval.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeCount

open Finset

/-- For Y = 2n, each prime contributes at most one factor of Y. -/
theorem central (n : ℕ) (hn : 0 < n) :
    2^(2*n) ≤ (2*n+1)*n.centralBinom ∧
    n.centralBinom ≤ (2*n)^(2*n).primesLE.card := by
  constructor
  · rw [pow_mul]
    exact Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  · have product : (∏ p ∈ (2*n).primesLE, p ^ n.centralBinom.factorization p) =
        n.centralBinom := by
      refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom n)
      apply prod_subset
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
      · intro p hp h
        have composite : ¬ p.Prime :=
          fun h' => h (Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp hp), h'⟩)
        rw [Nat.factorization_eq_zero_of_not_prime _ composite,pow_zero]
    rw [← product,← prod_const]
    exact prod_le_prod fun _ _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)

private theorem small {x : ℕ} (h : 8 ≤ x) : 2*x^2 + 1 ≤ 2^x := by
  induction x, h using Nat.le_induction with
  | base => decide
  | succ x h ih => rw [pow_succ 2]; nlinarith

theorem many {x : ℕ} (h : 8 ≤ x) : x < (2*x^2).primesLE.card := by
  obtain ⟨low,high⟩ := central (x^2) (by positivity)
  by_contra! few
  apply (lt_irrefl (2^(2*x^2) : ℕ))
  calc
    _ ≤ _ := low
    _ ≤ 2^x * (2^x)^x := by
      apply Nat.mul_le_mul (small h)
      exact high.trans ((Nat.pow_le_pow_right (by positivity) few).trans
        (Nat.pow_le_pow_left ((Nat.le_succ _).trans (small h)) x))
    _ < _ := by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by nlinarith)

/-- A prime exists in the search range, including the initial cases. -/
theorem above {x : ℕ} (hx : 0 < x) : ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ 2*x^2 := by
  by_cases h : 8 ≤ x
  · have large := many h
    by_contra! none
    have subset : (2*x^2).primesLE ⊆ Icc 1 x := by
      intro p hp
      obtain ⟨up,prime⟩ := Nat.mem_primesLE.mp hp
      exact mem_Icc.mpr ⟨prime.pos,le_of_not_gt fun gt => (none p prime gt).not_ge up⟩
    have := card_le_card subset
    rw [Nat.card_Icc] at this
    omega
  · by_cases a : x < 2
    · exact ⟨2,by decide,a,by nlinarith⟩
    by_cases b : x < 3
    · exact ⟨3,by decide,b,by nlinarith⟩
    by_cases c : x < 5
    · exact ⟨5,by decide,c,by nlinarith⟩
    exact ⟨11,by decide,by omega,by nlinarith⟩

end GraphCounting.Wilf.PrimeCount
