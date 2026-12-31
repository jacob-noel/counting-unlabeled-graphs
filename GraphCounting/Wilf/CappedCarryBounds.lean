module

public import GraphCounting.Wilf.CappedInterpolation
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The sample threshold for capped digits

At a sample the exponent 7(J+1) bounds log₂(2mc), as in §2.3.
The same proof applies beyond the sampled interval by increasing the
parameter a until 256a² is just below c.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

variable {m J c a : ℕ}

private theorem scale_le (hJ : 1 ≤ J) : scale J ≤ 2^(16*J^2) := by
  have bound : 4*J ≤ 2^(2*J) := by
    induction J, hJ using Nat.le_induction with
    | base => decide
    | succ J h ih =>
      rw [Nat.mul_succ, Nat.mul_succ, pow_add]
      omega
  calc
    scale J ≤ (2^(2*J))^(4*J) * 2^(8*J^2) :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left bound _))
    _ = 2^(16*J^2) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The integer form of 10 + 3 log₂(a) ≤ 7a for a ≥ 2. -/
private theorem log_bound (ha : 2 ≤ a) : 2^10 * a^3 ≤ 2^(7*a) := by
  have power : a ≤ 2^(a-1) := by
    have := Nat.lt_two_pow_self (n := a-1)
    omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left power 3)).trans
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- One common budget covers R, the number of possible slot counts
and the completed square. -/
private theorem budget (hm : 0 < m) (hJ : m ≤ J) (ha : J+1 ≤ a)
    (lo : 256*a^2 ≤ c) (size : 2*(m*c) ≤ 2^10 * a^3) :
    ∃ t : ℕ, 0 < t ∧ 2*(m*c) ≤ 2^t ∧ scale J * (c+1) * 2^((t+(J+1))^2) < 2^c := by
  have big : 2 ≤ a := by omega
  have bits := size.trans (log_bound big)
  have slots : c+1 ≤ 2^(7*a) := by
    have := Nat.le_mul_of_pos_left c hm
    have : 1 ≤ c := by nlinarith
    omega
  refine ⟨7*a, by omega, bits, ?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul (scale_le (by omega : 1 ≤ J)) slots))
  rw [← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith only [lo,big, Nat.pow_le_pow_left (show J ≤ a by omega) 2,
    Nat.pow_le_pow_left (show 7*a+(J+1) ≤ 8*a by omega) 2]

theorem carry_room (hm : 0 < m) (hJ : m ≤ J) (hc : 256*(J+1)^2 ≤ c) :
    ∃ t : ℕ, 0 < t ∧ 2*(m*c) ≤ 2^t ∧ scale J * (c+1) * 2^((t+(J+1))^2) < 2^c := by
  by_cases sample : c ≤ 257*(J+1)^2
  · apply budget hm hJ le_rfl hc
    nlinarith only [Nat.mul_le_mul (show m ≤ J+1 by omega) sample, Nat.zero_le ((J+1)^3)]
  · let a := c.sqrt/16
    have ha : J+1 ≤ a := by
      have : 16*(J+1) ≤ c.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hc])
      unfold a
      omega
    have lo : 256*a^2 ≤ c := by
      nlinarith only [Nat.pow_le_pow_left (show 16*a ≤ c.sqrt by unfold a; omega) 2,
        Nat.sqrt_le' c]
    have hi : c ≤ 256*(a+1)^2 := by
      nlinarith only [Nat.lt_succ_sqrt' c,
        Nat.pow_le_pow_left (show c.sqrt+1 ≤ 16*(a+1) by unfold a; omega) 2]
    apply budget hm hJ ha lo
    have bound := Nat.mul_le_mul (show m+1 ≤ a by omega) hi
    nlinarith only [bound,lo,Nat.le_self_pow (by decide : 2 ≠ 0) a,
      Nat.mul_le_mul_left (a^2) (show 2 ≤ a by omega)]

end GraphCounting.Wilf.Capped
