module

public import GraphCounting.Wilf.InsertionUpperLimit
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # The factorial margin in §12.4

Each binomial term costs at most n bits. The entire overhead is
therefore covered once the factorial exceeds 2 · 8ⁿ.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Upper

open Filter Real

theorem factorial_gap : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) + 1 + 2 * (log ((n.choose 2 : ℝ) + 1) / log 2) <
      log (n.factorial : ℝ) / log 2 := by
  filter_upwards [eventually_gt_atTop 0, Nat.eventually_mul_pow_lt_factorial_sub 2 (2^3) 0]
    with n pos gap
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have bits : log ((n.choose 2 : ℝ) + 1) / log 2 ≤ n := by
    rw [div_le_iff₀ h2, ← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.choose_lt_two_pow n 2 pos)
  have main : (n : ℝ) + 1 + 2*n < log (n.factorial : ℝ) / log 2 := by
    rw [Nat.sub_zero] at gap
    have bound : (2 : ℝ) * (2^3)^n < n.factorial := by exact_mod_cast gap
    have lt := log_lt_log (by positivity) bound
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at lt
    rw [lt_div_iff₀ h2]
    push_cast at lt
    linarith
  exact lt_of_le_of_lt (by gcongr) main

end GraphCounting.Wilf.Insertion.Upper
