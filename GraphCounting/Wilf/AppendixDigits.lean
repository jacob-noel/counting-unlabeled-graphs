module

public import GraphCounting.Wilf.AppendixCarry
import Mathlib.Tactic.FieldSimp

/-! # Integer replies and loss digits

The reply adjustment for Z cancels the internal term of the reference.
This leaves the very same integer division and interpolation as in §2.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Appendix

open Finset Padding GraphCounting.Wilf.Membership
open Capped (normalizer recover packed digit interpolate)

variable (w : Mode) {n c m j J d : ℕ}

def Mode.adjust (w : Mode) (m c value : ℕ) := value * 2^(w.offset m c)

def layerCount (n c m d : ℕ) :=
  ∑ s ∈ layer n c m d, M n s * 2^(w.score m s)

private theorem cast_sum {S : Finset (Multiset ℕ)} (h : S ⊆ partitions n) (m : ℕ) :
    ((∑ s ∈ S, M n s * 2^(w.score m s) : ℕ) : ℚ) =
      n.factorial * ∑ s ∈ S, weight w m s := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hz : (z s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (right_ne_zero_of_mul ((M_mul_z (h hs)).symm ▸ n.factorial_ne_zero))
  rw [Nat.cast_mul, ← M_mul_z (h hs), Nat.cast_mul, mul_assoc, weight,
    mul_div_cancel₀ _ hz, Nat.cast_pow, Nat.cast_ofNat]

theorem cast_count (n c m : ℕ) :
    (w.adjust m c (w.table n c) : ℚ) = n.factorial * ∑ s ∈ types n c, weight w m s := by
  rw [Mode.adjust, table_eq, sum_mul, ← cast_sum w (show types n c ⊆ partitions n from
    filter_subset _ _) m]
  refine congrArg Nat.cast (sum_congr rfl fun s hs => ?_)
  rw [Mode.score, (mem_types.mp hs).2.1, pow_add, mul_assoc]

theorem cast_layerCount (n c m d : ℕ) :
    (layerCount w n c m d : ℚ) = n.factorial * ∑ s ∈ layer n c m d, weight w m s :=
  cast_sum w (Subset.trans (filter_subset _ _) (filter_subset _ _)) m

theorem recover_eq (hm : 2 ≤ m) (size : n + j = m*c) (hd : d ≤ J) :
    recover n c m J d (scaledRow w J m j d c) = layerCount w n c m d := by
  have eq : scaledRow w J m j d c * n.factorial * 2^(reference m c) =
      layerCount w n c m d * (Capped.scale J * m^c * c.factorial * 2^(c*d)) := by
    apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_layerCount,
      ← scale_row w (show 0 < m by omega) hd, ← normalized_layer w hm size, normalizer]
    field_simp
  rw [recover, eq, Nat.mul_div_cancel _ (by unfold Capped.scale; positivity)]

private theorem scaled_split (hm : 2 ≤ m) (size : n + j = m*c) (hJ : J ≤ m*c) :
    2^(c*J) * (Capped.scale J : ℚ) * (normalizer m c 0 * (∑ s ∈ types n c, weight w m s)) =
      (descendingDigits (2^c) J (fun d => scaledRow w J m j d c) : ℚ) +
        ∑ d ∈ Ioc J (m*c), (Capped.scale J : ℚ) * row w m j d c / 2^(c*(d-J)) := by
  have interval : Ico (J+1) (m*c+1) = Ioc J (m*c) := by
    ext i
    simp only [mem_Ico, mem_Ioc]
    omega
  rw [expansion w hm size, ← sum_range_add_sum_Ico _ (Nat.succ_le_succ hJ), interval,
    mul_add, mul_sum, mul_sum, descendingDigits, Nat.cast_sum]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hd)
    have powers : (2 : ℚ)^(c*J) = 2^(c*(J-d)) * 2^(c*d) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel le]
    rw [Nat.cast_mul, ← scale_row w (show 0 < m by omega) le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, powers]
    field_simp
  · refine sum_congr rfl fun d hd => ?_
    have powers : (2 : ℚ)^(c*d) = 2^(c*(d-J)) * 2^(c*J) := by
      rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel (mem_Ioc.mp hd).1.le]
    rw [powers]
    field_simp

private theorem packed_floor (n c m J : ℕ) :
    (packed n c m J (w.adjust m c (w.table n c)) : ℤ) =
      ⌊2^(c*J) * (Capped.scale J : ℚ) * (normalizer m c 0 * (∑ s ∈ types n c, weight w m s))⌋ := by
  rw [packed, Int.natCast_ediv, ← Rat.floor_natCast_div_natCast]
  congr 1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_count w, normalizer,
    Nat.mul_zero, pow_zero, mul_one]
  have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

/-- Separate the arithmetic of extracting the integer part from the
estimate on omitted terms. -/
theorem packed_of_tail (hm : 2 ≤ m) (size : n + j = m*c) (hJ : J ≤ m*c)
    (nonneg : ∀ d, 0 ≤ row w m j d c)
    (small : (∑ d ∈ Ioc J (m*c), (Capped.scale J : ℚ) * row w m j d c / 2^(c*(d-J))) < 1) :
    packed n c m J (w.adjust m c (w.table n c)) =
      descendingDigits (2^c) J (fun d => scaledRow w J m j d c) := by
  apply Int.ofNat_inj.mp
  rw [packed_floor w, scaled_split w hm size hJ, Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun d _ => ?_), add_lt_add_right small _⟩
  exact div_nonneg (mul_nonneg (by positivity) (nonneg d)) (by positivity)

theorem interpolate_eq (_hN : 2*d ≤ N) (c : ℕ) {samples : ℕ → ℤ}
    (hs : ∀ i, i ≤ 2*d → samples i = (scaledRow w J m j d (N+i) : ℤ)) :
    interpolate N d c samples = scaledRow w J m j d c := by
  exact LagrangeRows.read_falling c (coefficient w J m j d) hs

end GraphCounting.Wilf.Appendix
