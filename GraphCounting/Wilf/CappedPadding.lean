module

public import GraphCounting.Wilf.Capped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The falling factorials in the equal-cycle expansion

Write j for the nonnegative deficit −ρ. For a fixed loss d the
residual types depend only on m, j, d and the number k of residual
slots. The number c of available slots enters through a falling
factorial, which vanishes automatically if k exceeds c.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset Padding

variable {n c m j k d : ℕ} {s : Multiset ℕ}

/-- Residual slots of a given loss, after all copies of m are removed.
The size equality also excludes k with m*k < j. -/
noncomputable def residual (m j k d : ℕ) :=
  (layer (m*k-j) k m d).filter fun s => m ∉ s ∧ s.sum + j = m*k

theorem mem_residual : s ∈ residual m j k d ↔
    m ∉ s ∧ s.sum + j = m*k ∧ (∀ x ∈ s, 0 < x) ∧ s.card ≤ k ∧ slotLoss m k s = d := by
  rw [residual, mem_filter, mem_layer]
  exact ⟨fun ⟨⟨_, hs⟩, h, he⟩ => ⟨h, he, hs⟩,
    fun ⟨h, he, hs⟩ => ⟨⟨by omega, hs⟩, h, he⟩⟩

/-- The inverse to padding records both the multiset and the empty slots. -/
theorem remove_copies (size : n + j = m*c) (hs : s ∈ layer n c m d) :
    core m s ∈ residual m j (c - s.count m) d := by
  obtain ⟨rfl, pos, card, loss⟩ := mem_layer.mp hs
  have len := card_pad m (s.count m) (core m s)
  have vol := sum_pad m (s.count m) (core m s)
  rw [pad_core] at len vol
  have slots : s.count m + (c - s.count m) = c := by omega
  refine mem_residual.mpr ⟨notMem_core _ _, ?_, ?_, by omega, ?_⟩
  · rw [← slots, Nat.mul_add] at size
    omega
  · exact fun x hx => pos x (Multiset.mem_of_le (core_le _ _) hx)
  · rw [← slotLoss_pad m (s.count m), pad_core, slots, loss]

theorem restore_copies (hm : 0 < m) (size : n + j = m*c) (hk : k ≤ c)
    (hs : s ∈ residual m j k d) : pad m (c-k) s ∈ layer n c m d := by
  obtain ⟨_, vol, pos, card, loss⟩ := mem_residual.mp hs
  have slots : c-k + k = c := Nat.sub_add_cancel hk
  refine mem_layer.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← slots, Nat.mul_add] at size
    rw [sum_pad]
    omega
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · rw [(Multiset.mem_replicate.mp hx).2]
      exact hm
    · exact pos x hx
  · rw [card_pad]
    omega
  · exact (congrArg (fun a => slotLoss m a (pad m (c-k) s)) slots.symm).trans
      ((slotLoss_pad _ _ _ _).trans loss)

/-- The falling-factorial coefficient for a single residual type. -/
def term (m k d : ℕ) (s : Multiset ℕ) : ℚ :=
  (m : ℚ)^k * 2^(k*d) / 2^(reference m k) * weight s

/-- Exponential factors are kept on opposite sides to use natural powers. -/
theorem exponent_balance (hm : 0 < m) (hs : s ∈ residual m j k d) (t : ℕ) :
    E (pad m t s) + (t+k)*d + reference m k =
      reference m (t+k) + k*d + E s := by
  obtain ⟨_, _, _, hk, rfl⟩ := mem_residual.mp hs
  rw [E_pad, reference_add]
  nlinarith only [congrArg (t * ·) (slotLoss_add_gcdSum hm hk)]

def normalizer (m c d : ℕ) : ℚ :=
  (m : ℚ)^c * c.factorial * 2^(c*d) / 2^(reference m c)

/-- All dependence on the cap has separated from the residual type. -/
theorem normalized_weight (hm : 0 < m) (hs : s ∈ residual m j k d) (t : ℕ) :
    normalizer m (t+k) d * weight (pad m t s) =
      ((t+k).descFactorial k : ℚ) * term m k d s := by
  have hf : t.factorial * (t+k).descFactorial k = (t+k).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := t+k) (k := k) (by omega)
  have he := congrArg (fun i => (2 : ℚ)^i) (exponent_balance hm hs t)
  simp only [pow_add] at he
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  rw [normalizer, term, weight, weight, z_pad t (mem_residual.mp hs).1, ← hf,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp
  rw [mul_comm (2^((t+k)*d) : ℚ), he]

/-- For fixed k the padding map is a bijection onto one fibre.
When k exceeds c the fibre is empty and the falling factorial is zero. -/
theorem sum_at_slots (hm : 0 < m) (size : n + j = m*c) (k d : ℕ) :
    (∑ s ∈ layer n c m d with c - s.count m = k, normalizer m c d * weight s) =
      (c.descFactorial k : ℚ) * ∑ s ∈ residual m j k d, term m k d s := by
  by_cases hk : k ≤ c
  · rw [mul_sum]
    symm
    apply sum_bij (fun s _ => pad m (c-k) s)
    · intro s hs
      refine mem_filter.mpr ⟨restore_copies hm size hk hs, ?_⟩
      rw [count_pad _ (mem_residual.mp hs).1]
      omega
    · intro a ha b hb eq
      exact add_left_cancel eq
    · intro s hs
      obtain ⟨hl, rfl⟩ := mem_filter.mp hs
      have hle := (mem_layer.mp hl).2.2.1
      have hcount := Multiset.count_le_card m s
      refine ⟨core m s, remove_copies size hl, ?_⟩
      rw [show c - (c - s.count m) = s.count m by omega, pad_core]
    · intro s hs
      simpa only [Nat.sub_add_cancel hk] using (normalized_weight hm hs (c-k)).symm
  · rw [Nat.descFactorial_of_lt (by omega : c < k), Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun _ h => by
      have := (mem_filter.mp h).2
      omega

/-- P_d evaluated in the falling-factorial basis. Its coefficients are
independent of c, and the truncation at 2d is exact. -/
noncomputable def row (m j d c : ℕ) : ℚ :=
  ∑ k ∈ range (2*d+1), (c.descFactorial k : ℚ) *
    ∑ s ∈ residual m j k d, term m k d s

/-- Equation (2.4) at one loss, valid even below the interpolation range. -/
theorem normalized_layer (hm : 0 < m) (size : n + j = m*c) (d : ℕ) :
    normalizer m c d * (∑ s ∈ layer n c m d, weight s) = row m j d c := by
  have cover : ∀ s ∈ layer n c m d, c - s.count m ∈ range (2*d+1) := by
    intro s hs
    obtain ⟨h, vol, pos, card, loss⟩ := mem_residual.mp (remove_copies size hs)
    rw [mem_range, Nat.lt_succ_iff, ← loss]
    exact (residual_bounds hm pos h card (by omega)).1
  rw [mul_sum, ← sum_fiberwise_of_maps_to cover, row]
  exact sum_congr rfl fun k _ => sum_at_slots hm size k d

/-- After dividing by the reference contribution, one unit of loss
shifts a row by c binary places. -/
theorem layer_shift (hm : 0 < m) (size : n + j = m*c) (d : ℕ) :
    normalizer m c 0 * (∑ s ∈ layer n c m d, weight s) = row m j d c / 2^(c*d) := by
  rw [eq_div_iff (by positivity), ← normalized_layer hm size, normalizer, normalizer,
    Nat.mul_zero, pow_zero]
  ring

theorem expansion (hm : 0 < m) (size : n + j = m*c) :
    normalizer m c 0 * F n c = ∑ d ∈ range (m*c+1), row m j d c / 2^(c*d) := by
  rw [by_loss n c m, mul_sum]
  exact sum_congr rfl fun d _ => layer_shift hm size d

/-- Equation (3.1) expresses every cap in terms of the same defect rows. -/
theorem defect_expansion (hc : c ≤ n) :
    F n c = (2 : ℚ)^(n.choose 2) / n.factorial *
      ∑ d ∈ Icc (n-c) n, row 1 0 d n / 2^(n*d) := by
  rw [by_defect hc, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [← layer_shift Nat.one_pos (by simp : n + 0 = 1*n), ← mul_assoc]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have cancel : (2 : ℚ)^(n.choose 2) / n.factorial * normalizer 1 n 0 = 1 := by
    simp only [normalizer, reference, Nat.cast_one, one_pow, Nat.mul_zero, pow_zero,
      mul_one, one_mul, show 1 / 2 = 0 by decide, Nat.add_zero]
    field_simp
  rw [cancel, one_mul]

end GraphCounting.Wilf.Capped
