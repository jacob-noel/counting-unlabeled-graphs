module

public import GraphCounting.Wilf.MarkerTime

/-!
# From individual label classes to unions of labels

A cell gives one coordinate for each unordered pair of labels, including
the diagonal. All formulas below use only those coordinates. When two
groups overlap, a shared label contributes its full ordered square to
the cross statistic. This includes the diagonal sum of its parts.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Turing.MultiTapeTM ComputableInPolyTime

variable {ι : Type} [LinearOrder ι]

/-- Read the recorded upper triangle, independently of label order. -/
def upper (A : ι × ι → ℕ) (i j : ι) : ℕ := A (min i j, max i j)

/-- Gcd sum inside a union, counting each unordered pair once. -/
def unionG (I : Finset ι) (A : ι × ι → ℕ) : ℕ :=
  (∑ i ∈ I, upper A i i) + ∑ i ∈ I, ∑ j ∈ I with i < j, upper A i j

/-- One cross contribution, including the ordered square for identical labels. -/
def crossEntry (S : ι → ℕ) (A : ι × ι → ℕ) (i j : ι) : ℕ :=
  if i = j then S i + 2 * upper A i i else upper A i j

/-- Cross sum for any two groups, including overlapping groups. -/
def unionCross (I J : Finset ι) (S : ι → ℕ) (A : ι × ι → ℕ) : ℕ :=
  ∑ i ∈ I, ∑ j ∈ J, crossEntry S A i j

section Correctness

variable [Fintype ι] {A : ι × ι → ℕ} {f : ι → Multiset ℕ} {S K : ι → ℕ}
  (ha : ∀ a ∈ triangle ι, entry f a = A a)

include ha

theorem upper_self (i : ι) : upper A i i = G (f i) := by
  rw [upper, min_self, max_self, ← ha (i,i) (by simp)]
  simp [entry]

theorem upper_ne {i j : ι} (hne : i ≠ j) : upper A i j = cross (f i) (f j) := by
  unfold upper
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, ← ha (i,j) (mem_triangle.mpr h.le)]
    simp [entry, hne]
  · rw [min_eq_right h.le, max_eq_left h.le, ← ha (j,i) (mem_triangle.mpr h.le), cross_comm]
    simp [entry, hne.symm]

theorem unionG_eq (I : Finset ι) : unionG I A = G (∑ i ∈ I, f i) := by
  rw [unionG, G_sum]
  congr 1
  · exact sum_congr rfl fun i _ => upper_self ha i
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hj =>
      upper_ne ha (ne_of_lt (mem_filter.mp hj).2)

omit ha [LinearOrder ι] [Fintype ι] in
private theorem cross_unions (I J : Finset ι) (f : ι → Multiset ℕ) :
    cross (∑ i ∈ I, f i) (∑ j ∈ J, f j) = ∑ i ∈ I, ∑ j ∈ J, cross (f i) (f j) := by
  rw [cross_comm, cross_sum]
  exact sum_congr rfl fun i _ => by rw [cross_comm, cross_sum]

theorem crossEntry_eq (hs : ∀ i, (f i).sum = S i) (i j : ι) :
    crossEntry S A i j = cross (f i) (f j) := by
  unfold crossEntry
  split
  · subst j
    rw [upper_self ha, ← hs, ← orderedSum_eq]
    rfl
  · next h => exact upper_ne ha h

theorem unionCross_eq (hs : ∀ i, (f i).sum = S i) (I J : Finset ι) :
    unionCross I J S A = cross (∑ i ∈ I, f i) (∑ j ∈ J, f j) := by
  rw [unionCross, cross_unions]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun i _ => crossEntry_eq ha hs _ i

theorem unionCross_of_tuples (hf : f ∈ tuples S K) (I J : Finset ι) :
    unionCross I J S A = cross (∑ i ∈ I, f i) (∑ j ∈ J, f j) :=
  unionCross_eq ha (fun i => (mem_tuples.mp hf i).1) I J

omit ha [LinearOrder ι] in
/-- The group population and size use the same finite sums of recorded
coordinates. All parts remain at least two. -/
theorem tuple_group (hf : f ∈ tuples S K) (I : Finset ι) :
    (∑ i ∈ I, f i).sum = ∑ i ∈ I, S i ∧
    (∑ i ∈ I, f i).card = ∑ i ∈ I, K i ∧
    ∀ x ∈ ∑ i ∈ I, f i, 2 ≤ x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    obtain ⟨hs,hk,large⟩ := mem_tuples.mp hf i
    rw [sum_insert hi, sum_insert hi, sum_insert hi, Multiset.sum_add, Multiset.card_add,
      hs, hk, ih.1, ih.2.1]
    exact ⟨rfl, rfl, fun x hx => (Multiset.mem_add.mp hx).elim (large x) (ih.2.2 x)⟩

end Correctness

section Time

variable [Fintype ι] {Y : Type} {src : Y ↪ List Bool} {A : Y → ι × ι → ℕ} {S : Y → ι → ℕ}
  (ha : ∀ a ∈ triangle ι, ComputableInPolyTime (fun y => A y a) src encUnary)

include ha

theorem upper_poly (i j : ι) :
    ComputableInPolyTime (fun y => upper (A y) i j) src encUnary :=
  ha (min i j, max i j) (mem_triangle.mpr ((min_le_left i j).trans (le_max_left i j)))

theorem unionG_poly (I : Finset ι) :
    ComputableInPolyTime (fun y => unionG I (A y)) src encUnary := by
  unfold unionG
  apply unary_add'
  · exact sum_poly I (a := fun y i => upper (A y) i i) fun i => upper_poly ha i i
  · apply sum_poly I (a := fun y i => ∑ j ∈ I with i < j, upper (A y) i j)
    intro i
    exact sum_poly _ (a := fun y => upper (A y) i) (upper_poly ha i)

theorem crossEntry_poly (hs : ∀ i, ComputableInPolyTime (fun y => S y i) src encUnary)
    (i j : ι) : ComputableInPolyTime (fun y => crossEntry (S y) (A y) i j) src encUnary := by
  by_cases h : i = j
  · simp only [crossEntry, ite_eq_left h]
    exact unary_add' (hs i) (unary_mul' (const 2) (upper_poly ha i i))
  · simp only [crossEntry, ite_eq_right h]
    exact upper_poly ha i j

theorem unionCross_poly (hs : ∀ i, ComputableInPolyTime (fun y => S y i) src encUnary)
    (I J : Finset ι) :
    ComputableInPolyTime (fun y => unionCross I J (S y) (A y)) src encUnary :=
  sum_poly I (a := fun y i => ∑ j ∈ J, crossEntry (S y) (A y) i j) fun i =>
    sum_poly J (a := fun y => crossEntry (S y) (A y) i) (crossEntry_poly ha hs i)

end Time
end GraphCounting.Wilf.Markers
