module

public import GraphCounting.Wilf.CappedInterpolation
import Mathlib.Tactic.FieldSimp

/-! # Integer numerators for the capped Burnside sums

Use the common denominator n! for every subset of the cycle types at order n.
With this convention the inverse of the row normalization is one exact
division, including when the cap or the requested order is zero.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset GraphCounting.Wilf.Membership Padding

variable {n c m j J d : ℕ}

noncomputable def count (n c : ℕ) : ℕ :=
  ∑ s ∈ types n c, M n s * fixedGraphs s

noncomputable def layerCount (n c m d : ℕ) : ℕ :=
  ∑ s ∈ layer n c m d, M n s * fixedGraphs s

private theorem cast_sum {S : Finset (Multiset ℕ)} (h : S ⊆ partitions n) :
    ((∑ s ∈ S, M n s * fixedGraphs s : ℕ) : ℚ) =
      n.factorial * ∑ s ∈ S, weight s := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hz : (z s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (right_ne_zero_of_mul ((M_mul_z (h hs)).symm ▸ n.factorial_ne_zero))
  rw [Nat.cast_mul, ← M_mul_z (h hs), Nat.cast_mul, mul_assoc, weight,
    mul_div_cancel₀ _ hz, fixedGraphs, Nat.cast_pow, Nat.cast_ofNat]

theorem cast_count (n c : ℕ) : (count n c : ℚ) = n.factorial * F n c :=
  cast_sum (filter_subset _ _)

theorem cast_layerCount (n c m d : ℕ) :
    (layerCount n c m d : ℚ) =
      n.factorial * ∑ s ∈ layer n c m d, weight s :=
  cast_sum (Subset.trans (filter_subset _ _) (filter_subset _ _))

theorem count_full (n : ℕ) : count n n = n.factorial * u n := by
  apply Nat.cast_injective (R := ℚ)
  rw [cast_count, full, Nat.cast_mul]

theorem count_le (n c : ℕ) : count n c ≤ n.factorial * u n := by
  rw [← count_full]
  apply sum_le_sum_of_subset (f := fun s => M n s * fixedGraphs s)
  intro s hs
  exact mem_filter.mpr ⟨(mem_filter.mp hs).1, card_le (mem_filter.mp hs).1⟩

theorem count_by_defect (hc : c ≤ n) :
    count n c = ∑ d ∈ Icc (n-c) n, layerCount n n 1 d := by
  apply Nat.cast_injective (R := ℚ)
  simp only [cast_count, by_defect hc, mul_sum, Nat.cast_sum, cast_layerCount]

/-- Undo both the scaling of the digit and the equal-cycle normalization. -/
def recover (n c m J d value : ℕ) : ℕ :=
  value * n.factorial * 2^(reference m c) / (scale J * m^c * c.factorial * 2^(c*d))

theorem recover_eq (hm : 0 < m) (size : n + j = m*c) (hd : d ≤ J) :
    recover n c m J d (scaledRow J m j d c) = layerCount n c m d := by
  have eq : scaledRow J m j d c * n.factorial * 2^(reference m c) =
      layerCount n c m d * (scale J * m^c * c.factorial * 2^(c*d)) := by
    apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cast_layerCount,
      ← scale_row hm hd, ← normalized_layer hm size, normalizer]
    field_simp
  rw [recover, eq, Nat.mul_div_cancel _ (by unfold scale; positivity)]

end GraphCounting.Wilf.Capped
