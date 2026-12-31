module

public import GraphCounting.Wilf.LayerStats
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Rounding sums of short products

With D = 1000 n^8 the relative width is at most 1/D. We keep (5.1)
in integers, using the common denominator D^s P. The estimate works
for arbitrary indexed products, including repetitions and empty ones.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch.Rounding

open Finset

variable {n s k : ℕ}

/-- The error per summand before division by P^s. -/
def error (n s : ℕ) : ℕ := (Q n ^ s - P n ^ s) + Q n ^ (s - 1)

/-- Numerator of (1 + 1/D)^s - 1 + (1 + 1/D)^(s-1)/P. -/
def numerator (D P s : ℕ) : ℕ :=
  ((D+1)^s - D^s) * P + D * (D+1)^(s-1)

private theorem power_step (D j : ℕ) :
    (D+1)^(j+1) - D^(j+1) ≤ (j+1) * (D+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = ((D+1)^(j+1) - D^(j+1)) * D + (D+1)^(j+1) := by
        have := Nat.mul_le_mul_right D (Nat.pow_le_pow_left (Nat.le_succ D) (j+1))
        simp only [Nat.succ_eq_add_one] at this
        rw [Nat.sub_mul, pow_succ _ (j+1), pow_succ D (j+1), Nat.mul_succ]
        omega
      _ ≤ (j+1) * (D+1)^j * (D+1) + (D+1)^(j+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul ih (Nat.le_succ D)) _
      _ = _ := by ring

theorem error_bound (hn : 0 < n) (hs : 1 ≤ s) :
    precision n ^ s * error n s ≤ numerator (precision n) (P n) s * P n ^ (s-1) := by
  obtain ⟨_,_,_,_,hw,_⟩ := interval_spec hn
  have width : precision n * Q n ≤ (precision n + 1) * P n := by
    rw [Nat.mul_sub] at hw
    rw [Nat.succ_mul]
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simp only [error, numerator, Nat.succ_sub_one, Nat.mul_add, Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_sub, ← mul_pow, ← mul_pow, Nat.mul_assoc, ← pow_succ', Nat.sub_mul, ← mul_pow,
      ← mul_pow]
    exact Nat.sub_le_sub_right (Nat.pow_le_pow_left width _) _
  · rw [pow_succ' (precision n), Nat.mul_assoc, ← mul_pow, Nat.mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _)

/-- The slack also permits three times as many terms, which simplifies
the singleton comparison when n is small. -/
theorem numerator_lt (hn : 0 < n) (hs : 1 ≤ s) (hs' : s ≤ 4) (hk : k ≤ 3 * n^6) :
    k * numerator (precision n) (P n) s < precision n ^ s * P n := by
  let D := precision n
  have hd : 0 < D := Nat.mul_pos (by decide) (Nat.pow_pos hn)
  have hp : D < P n := (interval_spec hn).1
  have small : 40 * k < D := by
    calc
      _ ≤ 40 * (3 * n^8) := Nat.mul_le_mul_left _ (hk.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right hn (by decide : 6 ≤ 8))))
      _ = 120 * n^8 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by decide : 120 < 1000) (Nat.pow_pos hn)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h : (D+1)^j ≤ 8 * D^j := by
    calc
      _ ≤ (2*D)^j := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (show 2^j ≤ 2^3 from
          Nat.pow_le_pow_right (by decide) (by omega))
  have b : (D+1)^(j+1) - D^(j+1) ≤ 4 * (8 * D^j) :=
    (power_step D j).trans (Nat.mul_le_mul hs' h)
  calc
    _ ≤ k * (4 * (8 * D^j) * P n + P n * (8 * D^j)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ b) (Nat.mul_le_mul hp.le h))
    _ = 40 * k * (D^j * P n) := by ring
    _ < D * (D^j * P n) := Nat.mul_lt_mul_of_pos_right small
      (Nat.mul_pos (Nat.pow_pos hd) (hd.trans hp))
    _ = _ := by rw [← Nat.mul_assoc, ← pow_succ']

theorem error_small (hn : 0 < n) (hs : 1 ≤ s) (hs' : s ≤ 4) (hk : k ≤ 3 * n^6) :
    k * error n s < P n ^ s := by
  have hp := (interval_spec hn).2.2.1.pos
  apply lt_of_mul_lt_mul_left' (a := precision n ^ s)
  calc
    _ = k * (precision n ^ s * error n s) := by ring
    _ ≤ k * (numerator (precision n) (P n) s * P n ^ (s-1)) :=
      Nat.mul_le_mul_left _ (error_bound hn hs)
    _ < _ := by
      simpa only [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel hs] using
        Nat.mul_lt_mul_of_pos_right (numerator_lt hn hs hs' hk) (Nat.pow_pos (n := s-1) hp)

/-- The integer quotient recovers the number of full-degree terms.
Only the product bounds are needed. -/
theorem digit {α : Type*} (T : Finset α) (degree term : α → ℕ)
    (hn : 0 < n) (hs : 1 ≤ s) (hs' : s ≤ 4) (ht : T.card ≤ n^6)
    (shape : ∀ i ∈ T, degree i ≤ s ∧ P n ^ degree i ≤ term i ∧ term i ≤ Q n ^ degree i) :
    (∑ i ∈ T, term i) / P n ^ s = (T.filter fun i => degree i = s).card := by
  let base := fun i => if degree i = s then P n ^ s else 0
  have est : ∀ i ∈ T, base i ≤ term i ∧ term i ≤ base i + error n s := by
    intro i hi
    obtain ⟨size,lo,up⟩ := shape i hi
    unfold base error
    split
    · rename_i h
      rw [h] at lo up
      omega
    · rename_i h
      have hq := (interval_spec hn).2.2.2.1.pos
      have := up.trans (Nat.pow_le_pow_right hq (show degree i ≤ s-1 by omega))
      omega
  have total : (∑ i ∈ T, base i) = (T.filter fun i => degree i = s).card * P n ^ s := by
    rw [← smul_eq_mul, ← sum_const, sum_filter]
  apply Nat.div_eq_of_lt_le
  · rw [← total]
    exact sum_le_sum fun i hi => (est i hi).1
  · rw [Nat.succ_mul, ← total]
    calc
      _ ≤ ∑ i ∈ T, (base i + error n s) := sum_le_sum fun i hi => (est i hi).2
      _ < _ := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
        exact Nat.add_lt_add_left (error_small hn hs hs' (show T.card ≤ 3*n^6 by omega)) _

end GraphCounting.Wilf.PrimeSearch.Rounding
