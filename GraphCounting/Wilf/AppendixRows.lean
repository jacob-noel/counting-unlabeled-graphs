module

public import GraphCounting.Wilf.AppendixResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The loss expansion on exact cycle counts

Only admissible residual types are used. Their equal-cycle normalizer,
scale and descending-factorial interpolation are the ones in §2.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership

variable (w : Mode) {n c m j k d J : ℕ} {s : Multiset ℕ}

def weight (m : ℕ) (s : Multiset ℕ) : ℚ := (2 : ℚ)^w.score m s / z s

def term (m k d : ℕ) (s : Multiset ℕ) : ℚ :=
  (m : ℚ)^k * 2^(k*d) / 2^(reference m k) * weight w m s

private theorem balance (hm : 0 < m) (hs : s ∈ residual m j k d) (t : ℕ) :
    w.score m (pad m t s) + (t+k)*d + reference m k =
      reference m (t+k) + k*d + w.score m s := by
  obtain ⟨_, _, _, hk, rfl⟩ := Capped.mem_residual.mp (mem_filter.mp hs).1
  rw [score_pad, reference_add]
  nlinarith only [congrArg (t * ·) (slotLoss_add_gcdSum hm hk)]

private theorem normalized_weight (hm : 0 < m) (hs : s ∈ residual m j k d) (t : ℕ) :
    Capped.normalizer m (t+k) d * weight w m (pad m t s) =
      ((t+k).descFactorial k : ℚ) * term w m k d s := by
  have hf : t.factorial * (t+k).descFactorial k = (t+k).factorial := by
    simpa using Nat.factorial_mul_descFactorial (n := t+k) (k := k) (by omega)
  have he := congrArg (fun i => (2 : ℚ)^i) (balance w hm hs t)
  simp only [pow_add] at he
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
  rw [Capped.normalizer, term, weight, weight,
    z_pad t (Capped.mem_residual.mp (mem_filter.mp hs).1).1, ← hf,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_add]
  field_simp
  rw [mul_comm (2^((t+k)*d) : ℚ), he]

/-- For fixed k the padding map is a bijection onto one fibre.
When k exceeds c the fibre is empty and the falling factorial is zero. -/
private theorem sum_at_slots (hm : 2 ≤ m) (size : n + j = m*c) (k d : ℕ) :
    (∑ s ∈ layer n c m d with c - s.count m = k, Capped.normalizer m c d * weight w m s) =
      (c.descFactorial k : ℚ) * ∑ s ∈ residual m j k d, term w m k d s := by
  by_cases hk : k ≤ c
  · rw [mul_sum]
    symm
    apply sum_bij (fun s _ => pad m (c-k) s)
    · intro s hs
      refine mem_filter.mpr ⟨restore hm size hk hs, ?_⟩
      rw [count_pad _ (Capped.mem_residual.mp (mem_filter.mp hs).1).1]
      omega
    · intro a ha b hb eq
      exact add_left_cancel eq
    · intro s hs
      obtain ⟨hl, rfl⟩ := mem_filter.mp hs
      have hle := (mem_layer.mp hl).2.1
      have hcount := Multiset.count_le_card m s
      refine ⟨core m s, remove size hl, ?_⟩
      rw [show c - (c - s.count m) = s.count m by omega, pad_core]
    · intro s hs
      simpa only [Nat.sub_add_cancel hk] using (normalized_weight w (by omega) hs (c-k)).symm
  · rw [Nat.descFactorial_of_lt (by omega : c < k), Nat.cast_zero, zero_mul]
    exact sum_eq_zero fun _ h => by
      have := (mem_filter.mp h).2
      omega

/-- P_d evaluated in the falling-factorial basis. Its coefficients are
independent of c, and the truncation at 2d is exact. -/
def row (m j d c : ℕ) : ℚ :=
  ∑ k ∈ range (2*d+1), (c.descFactorial k : ℚ) *
    ∑ s ∈ residual m j k d, term w m k d s

/-- The contribution of one loss, valid even below the interpolation range. -/
theorem normalized_layer (hm : 2 ≤ m) (size : n + j = m*c) (d : ℕ) :
    Capped.normalizer m c d * (∑ s ∈ layer n c m d, weight w m s) = row w m j d c := by
  have cover : ∀ s ∈ layer n c m d, c - s.count m ∈ range (2*d+1) := by
    intro s hs
    obtain ⟨h, vol, pos, card, loss⟩ := Capped.mem_residual.mp (mem_filter.mp (remove size hs)).1
    rw [mem_range, Nat.lt_succ_iff, ← loss]
    exact (residual_bounds (by omega) pos h card (by omega)).1
  rw [mul_sum, ← sum_fiberwise_of_maps_to cover, row]
  exact sum_congr rfl fun k _ => sum_at_slots w hm size k d

/-- After dividing by the reference contribution, one unit of loss
shifts a row by c binary places. -/
theorem layer_shift (hm : 2 ≤ m) (size : n + j = m*c) (d : ℕ) :
    Capped.normalizer m c 0 * (∑ s ∈ layer n c m d, weight w m s) = row w m j d c / 2^(c*d) := by
  rw [eq_div_iff (by positivity), ← normalized_layer w hm size, Capped.normalizer, Capped.normalizer,
    Nat.mul_zero, pow_zero]
  ring

theorem expansion (hm : 2 ≤ m) (size : n + j = m*c) :
    Capped.normalizer m c 0 * (∑ s ∈ types n c, weight w m s) =
      ∑ d ∈ range (m*c+1), row w m j d c / 2^(c*d) := by
  have cover : ∀ s ∈ types n c, slotLoss m c s ∈ range (m*c+1) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  rw [← sum_fiberwise_of_maps_to cover, mul_sum]
  exact sum_congr rfl fun d _ => layer_shift w hm size d

/-- After both denominators are cleared, each contribution is a natural number. -/
def scaledTerm (J m k d : ℕ) (s : Multiset ℕ) :=
  ((4*J).factorial / z s) * m^k * 2^(k*d) * 2^(8*J^2 - reference m k) * 2^(w.score m s)

theorem scale_term (hm : 0 < m) (hd : d ≤ J) (hs : s ∈ residual m j k d) :
    (Capped.scale J : ℚ) * term w m k d s = scaledTerm w J m k d s := by
  obtain ⟨h, vol, pos, card, loss⟩ := Capped.mem_residual.mp (mem_filter.mp hs).1
  have bounds := residual_bounds hm pos h card (by omega)
  rw [loss] at bounds
  have part : s ∈ partitions s.sum := mem_partitions.mpr ⟨rfl, pos⟩
  have dvd : z s ∣ (4*J).factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial (by omega : s.sum ≤ 4*J))
    rw [← M_mul_z part]
    exact dvd_mul_left _ _
  have hz : (z s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.pos_of_dvd_of_pos dvd (Nat.factorial_pos _)).ne'
  have exponent : reference m k ≤ 8*J^2 := by
    have volume : m*k ≤ 4*J := by omega
    have degree : k ≤ 2*J := by omega
    nlinarith only [reference_upper m k, Nat.mul_le_mul volume degree, Nat.zero_le (J^2)]
  have split : (2 : ℚ)^(8*J^2) = 2^(8*J^2 - reference m k) * 2^(reference m k) := by
    rw [← pow_add, Nat.sub_add_cancel exponent]
  simp only [Capped.scale, term, weight, scaledTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_div dvd hz, split]
  field_simp

def coefficient (J m j d k : ℕ) : ℕ :=
  ∑ s ∈ residual m j k d, scaledTerm w J m k d s

/-- Integer digits in the loss expansion (2.7). -/
def scaledRow (J m j d c : ℕ) : ℕ :=
  ∑ k ∈ range (2*d+1), c.descFactorial k * coefficient w J m j d k

theorem scale_row (hm : 0 < m) (hd : d ≤ J) (j c : ℕ) :
    (Capped.scale J : ℚ) * row w m j d c = scaledRow w J m j d c := by
  rw [row, mul_sum, scaledRow, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, mul_sum, Nat.cast_mul, coefficient, Nat.cast_sum]
  exact congrArg (_ * ·) (sum_congr rfl fun _ hs => scale_term w hm hd hs)

end GraphCounting.Wilf.Appendix
