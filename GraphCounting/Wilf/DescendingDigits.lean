module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Natural-number digits in descending order -/

@[expose] public section

namespace GraphCounting.Wilf

open Finset

/-- Pack digits zero through `r` from most to least significant. -/
def descendingDigits (base r : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (r + 1), d i * base ^ (r - i)

theorem descendingDigits_succ (base r : ℕ) (d : ℕ → ℕ) :
    descendingDigits base (r + 1) d = descendingDigits base r d * base + d (r+1) := by
  unfold descendingDigits
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  have : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [show r + 1 - i = r - i + 1 by omega, pow_succ, mul_assoc]

/-- Larger indices are discarded by integer division, smaller indices
by the final remainder. -/
theorem descendingDigits_read {base r o : ℕ} {d : ℕ → ℕ}
    (bound : ∀ i ≤ r, d i < base) (ho : o ≤ r) :
    descendingDigits base r d / base ^ (r - o) % base = d o := by
  induction r with
  | zero =>
    have h := Nat.mod_eq_of_lt (bound 0 le_rfl)
    have eq : o = 0 := by omega
    simp [descendingDigits, eq, h]
  | succ r ih =>
    rw [descendingDigits_succ]
    have h := bound (r + 1) le_rfl
    by_cases last : o = r + 1
    · rw [last, Nat.sub_self, pow_zero, Nat.div_one, add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h]
    have low : o ≤ r := by omega
    rw [show r + 1 - o = r - o + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]
    exact ih (fun i hi => bound i (by omega)) low

end GraphCounting.Wilf
