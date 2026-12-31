module

public import GraphCounting.Wilf.CappedCounts
public import GraphCounting.Wilf.DescendingDigits
import Mathlib.Tactic.FieldSimp

/-! # Reading the digits of the capped sum

The available reply is the numerator n! F(n,c). Divide once after
multiplying by all the factors in (2.7). The fractional remainder is
exactly the tail of the loss expansion.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset Padding

variable {n c m j J d : ℕ}

def packed (n c m J reply : ℕ) : ℕ :=
  2^(c*J) * scale J * m^c * c.factorial * reply / (n.factorial * 2^(reference m c))

def digit (n c m J d reply : ℕ) : ℕ :=
  packed n c m J reply / (2^c)^(J-d) % 2^c

private theorem scaled_split (hm : 0 < m) (size : n + j = m*c) (hJ : J ≤ m*c) :
    2^(c*J) * (scale J : ℚ) * (normalizer m c 0 * F n c) =
      (descendingDigits (2^c) J (fun d => scaledRow J m j d c) : ℚ) +
        ∑ d ∈ Ioc J (m*c), (scale J : ℚ) * row m j d c / 2^(c*(d-J)) := by
  have interval : Ico (J+1) (m*c+1) = Ioc J (m*c) := by
    ext i
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [expansion hm size, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hJ), interval,
    mul_add, mul_sum, mul_sum, descendingDigits, Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hd)
    have powers : (2 : ℚ)^(c*J) = 2^(c*(J-d)) * 2^(c*d) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel le]
    rw [Nat.cast_mul, ← scale_row hm le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, powers]
    field_simp
  · refine sum_congr rfl fun d hd => ?_
    have powers : (2 : ℚ)^(c*d) = 2^(c*(d-J)) * 2^(c*J) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (mem_Ioc.mp hd).1.le]
    rw [powers]
    field_simp

private theorem packed_floor (n c m J : ℕ) :
    (packed n c m J (count n c) : ℤ) =
      ⌊2^(c*J) * (scale J : ℚ) * (normalizer m c 0 * F n c)⌋ := by
  rw [packed, Int.natCast_ediv, ← Rat.floor_natCast_div_natCast]
  congr 1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_count, normalizer,
    Nat.mul_zero, pow_zero, mul_one]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- Separate the arithmetic of extracting the integer part from the
estimate on omitted terms. -/
theorem packed_of_tail (hm : 0 < m) (size : n + j = m*c) (hJ : J ≤ m*c)
    (nonneg : ∀ d, 0 ≤ row m j d c)
    (small : (∑ d ∈ Ioc J (m*c), (scale J : ℚ) * row m j d c / 2^(c*(d-J))) < 1) :
    packed n c m J (count n c) =
      descendingDigits (2^c) J (fun d => scaledRow J m j d c) := by
  apply Int.ofNat_inj.mp
  rw [packed_floor, scaled_split hm size hJ, Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun d _ => ?_), add_lt_add_right small _⟩
  exact div_nonneg (mul_nonneg (by positivity) (nonneg d)) (by positivity)

end GraphCounting.Wilf.Capped
