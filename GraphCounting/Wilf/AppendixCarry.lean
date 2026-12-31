module

public import GraphCounting.Wilf.AppendixRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Carry control for exact cycle counts

For the estimate in §2.3 put each retained digit and the first discarded
digit at the units place. The remaining terms decay by one place per
loss. Grouping by the number of residual slots bounds the entire sum.
-/

@[expose] public section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership

variable (w : Mode) {m J j c k d t : ℕ} {s : Multiset ℕ}

theorem row_nonneg (m j d c : ℕ) : 0 ≤ row w m j d c := by
  unfold row term weight
  exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

/-- The loss pays the quadratic term in k. Completing the square
leaves an exponent independent of the residual type and its loss. -/
private theorem exponent_le (hm : 0 < m) (hs : s ∈ residual m j k d) (hk : k ≤ c)
    (ht : 0 < t) (J : ℕ) :
    (t-1)*k + k*d + w.score m s ≤ (t+(J+1))^2 + reference m k + c*(d-(J+1)) := by
  have loss := score_bound w hm hs
  have split := Nat.mul_le_mul_left k (show d ≤ J+1 + (d-(J+1)) by omega)
  nlinarith only [loss, split, Nat.mul_le_mul_right (d-(J+1)) hk,
    congrArg (· * k) (Nat.sub_add_cancel ht), Nat.zero_le k,
    two_mul_le_add_sq k (2*(t+(J+1)))]

private theorem numerator_le (hm : 0 < m) (hs : s ∈ residual m j k d) (hk : k ≤ c)
    (ht : 0 < t) (hb : 2*(m*c) ≤ 2^t) (J : ℕ) :
    c.descFactorial k * m^k * 2^(k*d) * 2^(w.score m s) ≤
      2^((t+(J+1))^2) * 2^(reference m k) * 2^(c*(d-(J+1))) := by
  have bound : c*m ≤ 2^(t-1) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [mul_comm c, ← pow_succ', Nat.sub_add_cancel ht]
    exact hb
  have coeff : c.descFactorial k * m^k ≤ (2^(t-1))^k :=
    (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow c k)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left bound k)
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ coeff))
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (exponent_le w hm hs hk ht J)

private theorem contribution_le (hm : 0 < m) (hs : s ∈ residual m j k d) (hk : k ≤ c)
    (ht : 0 < t) (hb : 2*(m*c) ≤ 2^t) (J : ℕ) :
    (c.descFactorial k : ℚ) * term w m k d s / 2^(c*(d-(J+1))) ≤
      2^((t+(J+1))^2) * (1 / (z s : ℚ)) := by
  have part : s ∈ partitions s.sum := mem_partitions.mpr ⟨rfl, (Capped.mem_residual.mp (mem_filter.mp hs).1).2.2.1⟩
  have hz : (z s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul ((M_mul_z part).symm ▸ s.sum.factorial_ne_zero))
  have pos : 0 < (z s : ℚ) := lt_of_le_of_ne (by positivity) hz.symm
  rw [term, weight]
  field_simp
  have H := Nat.cast_le (α := ℚ) |>.mpr (numerator_le w hm hs hk ht hb J)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at H
  linarith only [H]

/-- Conjugacy classes of all types partition the symmetric group. -/
private theorem mass_eq_one (n : ℕ) :
    ∑ s ∈ partitions n, 1 / (z s : ℚ) = 1 := by
  have total := sum_fullType n (fun _ => (1 : ℚ))
  simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at total
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℚ) ≠ 0)
  rw [mul_one, mul_sum]
  apply Eq.trans _ total.symm
  refine sum_congr rfl fun s hs => ?_
  have hz : (z s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul ((M_mul_z hs).symm ▸ n.factorial_ne_zero))
  rw [← M_mul_z hs, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hz, mul_one]

/-- At fixed k the residual types have one size, and each type has one loss. -/
private theorem residual_mass (m j k : ℕ) (D : Finset ℕ) :
    ∑ d ∈ D, ∑ s ∈ residual m j k d, 1 / (z s : ℚ) ≤ 1 := by
  have subset (d : ℕ) : residual m j k d ⊆ {s ∈ partitions (m*k-j) | slotLoss m k s = d} := by
    intro s hs
    obtain ⟨_, vol, pos, _, loss⟩ := Capped.mem_residual.mp (mem_filter.mp hs).1
    exact mem_filter.mpr ⟨mem_partitions.mpr ⟨by omega, pos⟩, loss⟩
  calc
    _ ≤ ∑ d ∈ D, ∑ s ∈ partitions (m*k-j) with slotLoss m k s = d, 1 / (z s : ℚ) :=
      sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg (subset d) fun _ _ _ => by positivity
    _ ≤ ∑ s ∈ partitions (m*k-j), 1 / (z s : ℚ) := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = 1 := mass_eq_one _

/-- Make the slot range independent of d before interchanging the two sums. -/
private theorem row_at_slots (hm : 0 < m) (j d c : ℕ) :
    row w m j d c = ∑ k ∈ range (c+1), (c.descFactorial k : ℚ) *
      ∑ s ∈ residual m j k d, term w m k d s := by
  unfold row
  rcases le_total (2*d) c with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    rw [mem_range] at hk
    suffices residual m j k d = ∅ by rw [this, sum_empty, mul_zero]
    refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    obtain ⟨none, vol, pos, card, loss⟩ := Capped.mem_residual.mp (mem_filter.mp hs).1
    have := (residual_bounds hm pos none card (by omega)).1
    omega
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    rw [mem_range] at hk
    rw [Nat.descFactorial_of_lt (by omega : c < k), Nat.cast_zero, zero_mul]

private theorem rows_le (hm : 0 < m) (ht : 0 < t) (hb : 2*(m*c) ≤ 2^t)
    (J j : ℕ) (D : Finset ℕ) :
    ∑ d ∈ D, row w m j d c / 2^(c*(d-(J+1))) ≤ (c+1 : ℚ) * 2^((t+(J+1))^2) := by
  simp only [row_at_slots w hm, mul_sum, sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ _k ∈ range (c+1), (2 : ℚ)^((t+(J+1))^2) := by
      refine sum_le_sum fun k hk => ?_
      have bound := Nat.le_of_lt_succ (mem_range.mp hk)
      calc
        _ ≤ ∑ d ∈ D, ∑ s ∈ residual m j k d, (2 : ℚ)^((t+(J+1))^2) * (1 / (z s : ℚ)) :=
          sum_le_sum fun _ _ => sum_le_sum fun _ hs => contribution_le w hm hs bound ht hb J
        _ ≤ 2^((t+(J+1))^2) := by
          simp only [← mul_sum]
          exact mul_le_of_le_one_right (by positivity) (residual_mass m j k D)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- A simultaneous bound on the digits and the shifted tail in §2.3. -/
noncomputable def digitSum (J m j c : ℕ) : ℚ :=
  ∑ d ∈ range (m*c+1), (Capped.scale J : ℚ) * row w m j d c / 2^(c*(d-(J+1)))

theorem digitSum_lt (hm : 0 < m) (hJ : m ≤ J) (hc : 256*(J+1)^2 ≤ c) (j : ℕ) :
    digitSum w J m j c < 2^c := by
  obtain ⟨t, ht, hb, room⟩ := Capped.carry_room hm hJ hc
  unfold digitSum
  simp only [mul_div_assoc, ← mul_sum]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (rows_le w hm ht hb J j (range (m*c+1))) (by positivity))
  rw [← mul_assoc]
  exact_mod_cast room

theorem scaledRow_lt (hm : 0 < m) (hJ : m ≤ J) (hc : 256*(J+1)^2 ≤ c)
    (hd : d ≤ J) (j : ℕ) : scaledRow w J m j d c < 2^c := by
  have hd' : d ∈ range (m*c+1) := by
    have := Nat.mul_le_mul_right c hm
    rw [mem_range]
    nlinarith
  have h : (scaledRow w J m j d c : ℚ) ≤ digitSum w J m j c := by
    unfold digitSum
    have nn (a : ℕ) (_ : a ∈ range (m*c+1)) :
        0 ≤ (Capped.scale J : ℚ) * row w m j a c / 2^(c*(a-(J+1))) :=
      div_nonneg (mul_nonneg (by positivity) (row_nonneg w _ _ _ _)) (by positivity)
    have one := single_le_sum nn hd'
    rwa [Nat.sub_eq_zero_of_le (by omega : d ≤ J+1), Nat.mul_zero, pow_zero, div_one,
      scale_row w hm hd] at one
  exact_mod_cast lt_of_le_of_lt h (digitSum_lt w hm hJ hc j)

theorem tail_lt_one (hm : 0 < m) (hJ : m ≤ J) (hc : 256*(J+1)^2 ≤ c) (j : ℕ) :
    (∑ d ∈ Ioc J (m*c), (Capped.scale J : ℚ) * row w m j d c / 2^(c*(d-J))) < 1 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2 : ℚ)^c by positivity)
  rw [one_mul, sum_mul]
  apply lt_of_le_of_lt _ (digitSum_lt w hm hJ hc j)
  calc
    _ = ∑ d ∈ Ioc J (m*c), (Capped.scale J : ℚ) * row w m j d c / 2^(c*(d-(J+1))) := by
      refine sum_congr rfl fun d hd => ?_
      have := (mem_Ioc.mp hd).1
      rw [show d-J = d-(J+1)+1 by omega, Nat.mul_succ, pow_add]
      field_simp
    _ ≤ digitSum w J m j c := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun _ hd => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hd).2)
      · exact fun _ _ _ => div_nonneg
          (mul_nonneg (by positivity) (row_nonneg w _ _ _ _)) (by positivity)

end GraphCounting.Wilf.Appendix
