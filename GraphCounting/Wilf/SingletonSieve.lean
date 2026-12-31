module

public import GraphCounting.Wilf.SingletonCells
import GraphCounting.Wilf.Capped
import Mathlib.Data.Nat.Choose.Sum

/-! # Removing ones by inclusion and exclusion

Each term counts tuples of permutations with some distinguished fixed
points. The alternating sum factors over classes for each individual
tuple. Any fixed point makes one factor vanish.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset GraphCounting.Wilf.Membership

variable {ι : Type} [Fintype ι] [LinearOrder ι]

private theorem one_class {b B : ℕ} (hb : b ≤ B) :
    ∑ h ∈ range (B+1), (-1 : ℤ)^h * b.choose h = if b = 0 then 1 else 0 := by
  rw [← Int.alternating_sum_range_choose]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hb))
  intro h _ hh
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hh; omega),
    Nat.cast_zero, mul_zero]

theorem cancel_choices {B : ℕ} {b : ι → ℕ} (hb : ∀ i, b i ≤ B) :
    (∑ h ∈ Fintype.piFinset (fun _ : ι => range (B+1)),
      (-1 : ℤ)^(∑ i, h i) * choices b h) = if ∀ i, b i = 0 then 1 else 0 := by
  have split (h : ι → ℕ) :
      (-1 : ℤ)^(∑ i, h i) * choices b h = ∏ i, ((-1 : ℤ)^(h i) * (b i).choose (h i)) := by
    rw [prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, choices, Nat.cast_prod]
  simp_rw [split]
  rw [← prod_univ_sum (fun _ : ι => range (B+1)) (fun i j => (-1 : ℤ)^j * (b i).choose j)]
  simp_rw [one_class (hb _)]
  split
  next h => exact prod_eq_one fun i _ => ite_eq_left (h i)
  next h =>
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem no_ones {S K : ι → ℕ} {A : ι × ι → ℕ} :
    ((positiveFibre S K A).filter fun f => ∀ i, ones f i = 0) =
      (tuples S K).filter fun f => ∀ a ∈ triangle ι, entry f a = A a := by
  ext f
  simp only [mem_filter, mem_positiveFibre, mem_tuples, ones, Multiset.count_eq_zero]
  constructor
  · rintro ⟨⟨parts, cell⟩, h⟩
    refine ⟨fun i => ⟨(parts i).1, (parts i).2.1, fun x hx => ?_⟩, cell⟩
    have ne : x ≠ 1 := fun eq => h i (eq ▸ hx)
    have := (parts i).2.2 x hx
    omega
  · rintro ⟨parts, cell⟩
    refine ⟨⟨fun i => ⟨(parts i).1, (parts i).2.1, fun x hx => ?_⟩, cell⟩, fun i hi => ?_⟩
    · have := (parts i).2.2 x hx
      omega
    · have := (parts i).2.2 1 hi
      omega

/-- Equation (4.6), with each mass multiplied by the product of the
original class factorials. A common bound B on the totals suffices. -/
theorem singleton_sieve {S : ι → ℕ} {B : ℕ} (bound : ∀ i, S i ≤ B)
    (K : ι → ℕ) (A : ι × ι → ℕ) :
    (∑ h ∈ Fintype.piFinset (fun _ : ι => range (B+1)),
      (-1 : ℤ)^(∑ i, h i) * markedCell S K A h) = cell S K A := by
  simp only [markedCell_eq, Nat.cast_sum, Nat.cast_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  let W (f : ι → Multiset ℕ) := ∏ i, M (S i) (f i)
  trans ∑ f ∈ (positiveFibre S K A).filter (fun f => ∀ i, ones f i = 0), (W f : ℤ)
  · rw [sum_filter]
    refine sum_congr rfl fun f hf => ?_
    have le (i : ι) : ones f i ≤ B := by
      obtain ⟨eq, _, pos⟩ := (mem_positiveFibre.mp hf).1 i
      exact (Multiset.count_le_card 1 (f i)).trans
        ((Capped.card_le (mem_partitions.mpr ⟨eq, pos⟩)).trans (bound i))
    rw [← sum_mul, cancel_choices le]
    simp [W, ite_mul]
  · rw [no_ones, cell, Nat.cast_sum]
    refine sum_congr rfl fun f hf => ?_
    have parts := mem_tuples.mp (mem_filter.mp hf).1
    exact congrArg Nat.cast (prod_congr rfl fun i _ =>
      M_eq_classSize (parts i).1 (parts i).2.2)

end GraphCounting.Wilf.Markers
