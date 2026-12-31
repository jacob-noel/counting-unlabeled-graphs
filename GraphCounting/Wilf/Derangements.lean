module

public import GraphCounting.Wilf.Classes
public import GraphCounting.Wilf.Exponent
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! # Integer tables on fixed-point-free permutations

The cycle type omits singleton cycles. Requiring its sum to be the
whole population therefore excludes every fixed point.
-/

@[expose] public section

namespace GraphCounting.Wilf

open Finset Equiv

/-- Sum with both within-cycle and between-cycle contributions. -/
noncomputable def D (v c : ℕ) : ℕ :=
  ∑ σ ∈ fibre v v c, 2 ^ E σ.cycleType

/-- The gcd table retains only the contributions between different cycles. -/
noncomputable def Z (v c : ℕ) : ℕ :=
  ∑ σ ∈ fibre v v c, 2 ^ G σ.cycleType

theorem two_mul_card_le {m : Multiset ℕ} (hm : ∀ x ∈ m, 2 ≤ x) :
    2 * m.card ≤ m.sum := by
  simpa [Nat.mul_comm] using Multiset.card_nsmul_le_sum hm

theorem empty_fibre {n v c : ℕ} (h : v < 2 * c) : fibre n v c = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  obtain ⟨rfl, rfl⟩ := mem_fibre.mp hσ
  exact h.not_ge (two_mul_card_le fun _ => Perm.two_le_of_mem_cycleType)

theorem D_zero (v c : ℕ) (h : v < 2 * c) : D v c = 0 := by
  rw [D, empty_fibre h, sum_empty]

theorem Z_zero (v c : ℕ) (h : v < 2 * c) : Z v c = 0 := by
  rw [Z, empty_fibre h, sum_empty]

/-- Each row of the ordered gcd sum is bounded by the sum of the parts. -/
theorem gcdSum_le (a : ℕ) {m : Multiset ℕ} (hm : ∀ x ∈ m, 2 ≤ x) :
    gcdSum a m ≤ m.sum :=
  Multiset.sum_map_le_sum (Nat.gcd a) fun x hx =>
    Nat.gcd_le_right a (lt_of_lt_of_le (by decide : 0 < 2) (hm x hx))

theorem two_mul_H_le (m : Multiset ℕ) : 2 * H m ≤ m.sum := by
  rw [H, ← Multiset.sum_map_mul_left]
  exact Multiset.sum_map_le_sum _ fun x _ => Nat.mul_div_le x 2

theorem E_le {m : Multiset ℕ} (hm : ∀ x ∈ m, 2 ≤ x) :
    E m ≤ m.sum * m.card / 2 := by
  have row : orderedSum m ≤ m.sum * m.card := by
    simpa [orderedSum, Nat.mul_comm] using Multiset.sum_map_le_sum_map (s := m)
      (fun x => gcdSum x m) (fun _ => m.sum) (fun x _ => gcdSum_le x hm)
  rw [orderedSum_eq] at row
  unfold E
  have := two_mul_H_le m
  omega

theorem D_le (v c : ℕ) : D v c ≤ v.factorial * 2 ^ (v * c / 2) := by
  have size : (fibre v v c).card ≤ v.factorial := by
    simpa [Fintype.card_perm] using card_le_univ (fibre v v c)
  apply le_trans _ (Nat.mul_le_mul_right _ size)
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro σ hσ
  obtain ⟨hs, hc⟩ := mem_fibre.mp hσ
  have he := E_le (m := σ.cycleType) fun _ => Perm.two_le_of_mem_cycleType
  rw [hs, hc] at he
  exact Nat.pow_le_pow_right (by decide) he

theorem Z_le_D (v c : ℕ) : Z v c ≤ D v c :=
  sum_le_sum fun _ _ => Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

end GraphCounting.Wilf
