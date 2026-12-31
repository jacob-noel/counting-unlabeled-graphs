module

public import GraphCounting.Wilf.CappedSample
public import GraphCounting.Wilf.CappedCarry

/-! # Correctness of the common sampling interval

The estimates for the rescaled tail apply before interpolation. No lower
bound on the target order is needed once the samples have been decoded.
-/

@[expose] public section

namespace GraphCounting.Wilf.Capped

open Finset

variable {n c m j J d : ℕ}

theorem start_large (J : ℕ) : 2*J ≤ start J := by
  unfold start
  nlinarith

private theorem sample_volume (hm : 0 < m) (hc : start J ≤ c) : J ≤ m*c := by
  have := start_large J
  have := Nat.mul_le_mul_right c hm
  omega

/-- Equation (2.7), expressed with integer division of the scaled reply. -/
theorem packed_eq (hm : 0 < m) (size : n + j = m*c) (hJ : m ≤ J) (hc : start J ≤ c) :
    packed n c m J (count n c) =
      descendingDigits (2^c) J (fun d => scaledRow J m j d c) :=
  packed_of_tail hm size (sample_volume hm hc) (fun d => row_nonneg m j d c)
    (tail_lt_one hm hJ hc j)

theorem digit_eq (hm : 0 < m) (size : n + j = m*c) (hJ : m ≤ J) (hc : start J ≤ c)
    (hd : d ≤ J) :
    digit n c m J d (count n c) = scaledRow J m j d c := by
  rw [digit, packed_eq hm size hJ hc]
  exact descendingDigits_read (fun _ h => scaledRow_lt hm hJ hc h j) hd

/-- The same 2J+1 numerator replies work for every target at this offset. -/
theorem decodeLayer_eq (hm : 0 < m) (size : n + j = m*c) (hJ : m ≤ J)
    (hj : j ≤ J) (hd : d ≤ J) {reply : ℕ → ℕ}
    (answers : ∀ i ≤ 2*J, reply i = count (m*(start J+i)-j) (start J+i)) :
    decodeLayer m j c J d reply = layerCount n c m d := by
  have deg := (Nat.mul_le_mul_left 2 hd).trans (start_large J)
  unfold decodeLayer
  rw [show m*c-j = n by omega, ← recover_eq hm size hd]
  congr 1
  apply interpolate_eq deg
  intro i hi
  have hc := Nat.le_add_right (start J) i
  have fits := hj.trans (sample_volume hm hc)
  rw [sample, answers i (hi.trans (Nat.mul_le_mul_left 2 hd))]
  exact congrArg Nat.cast (digit_eq hm (Nat.sub_add_cancel fits) hJ hc hd)

theorem requests_eq (hm : 0 < m) (size : n + j = m*c) (hJ : m ≤ J)
    (hj : j ≤ J) (hd : d ≤ J) :
    decodeLayer m j c J d
      (fun i => ((requests m j J).map (Function.uncurry count)).getD i 0) =
        layerCount n c m d := by
  apply decodeLayer_eq hm size hJ hj hd
  intro i hi
  rw [requests, orders, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi)]
  rfl

private theorem count_min (n c : ℕ) : count n (min c n) = count n c := by
  have h : types n (min c n) = types n c := by
    ext s
    simp only [types, mem_filter, le_min_iff]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, card_le h.1⟩⟩
  rw [count, h]
  rfl

/-- Proposition 3.1. One graph interval supplies all orders through J,
even when the requested cap is redundant. -/
theorem decodeCap_eq (hJ : 1 ≤ J) (hn : n ≤ J) (c : ℕ) :
    decodeCap J n c ((orders J).map u) = count n c := by
  have interval : Icc (n-min c n) n = (range (n+1)).filter (n-c ≤ ·) := by
    ext i
    simp only [mem_Icc, mem_filter, mem_range]
    omega
  rw [← count_min n c, count_by_defect (min_le_right _ _), interval,
    decodeCap, ← sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have le := (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)).trans hn
  apply decodeLayer_eq (by decide) (by simp) hJ (Nat.zero_le _) le
  intro i hi
  rw [orders, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le hi), one_mul, Nat.sub_zero, count_full]
  rfl

end GraphCounting.Wilf.Capped
