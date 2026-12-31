module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Size
import Mathlib.Algebra.Group.Nat.Defs

/-! # Binary lengths for the identity term -/

@[expose] public section

namespace GraphCounting.Wilf.Membership

/-- Once a multiple of the binary length fits at one power of two,
it fits throughout every subsequent binary-length interval. -/
theorem length_fits {C k n : ℕ} (base : C * (k+2) ≤ 2^k) (large : 2^k ≤ n) :
    C * (n.size+1) ≤ n := by
  have step (j : ℕ) (hj : k ≤ j) : C * (j+2) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j _ ih =>
      rw [pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      rw [mul_assoc]
      exact Nat.mul_le_mul_left C (by omega)
  have h := Nat.lt_size.mpr large
  have hsize : n.size - 1 < n.size := by omega
  have le := step (n.size - 1) (by omega)
  rw [show n.size - 1 + 2 = n.size + 1 by omega] at le
  exact le.trans (Nat.lt_size.mp hsize)

/-- Bounding each factor by a power of two costs at most `n * n.size` bits. -/
theorem factorial_le_binary (n : ℕ) : n.factorial ≤ 2^(n*n.size) := by
  rw [mul_comm n, pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_size_self n).le n)

end GraphCounting.Wilf.Membership
