module

public import GraphCounting.Wilf.SingletonShift

/-! # The shifted positive cell as a count of marked fixed points

For a fixed shift h, insert hᵢ distinguished ones in each class. This
identifies a positive cell of the smaller sizes with precisely the types
in the original cell having enough ones. The binomial factors account for
the choices of labels and marks on opposite sides of this bijection.
-/

@[expose] public section

namespace GraphCounting.Wilf.Markers

open Finset Padding GraphCounting.Wilf.Membership

variable {ι : Type} [Fintype ι] [LinearOrder ι]
  {S K h : ι → ℕ} {A : ι × ι → ℕ} {f : ι → Multiset ℕ}

noncomputable def positiveFibre (S K : ι → ℕ) (A : ι × ι → ℕ) :=
  (positiveTuples S K).filter fun f => ∀ a ∈ triangle ι, entry f a = A a

theorem mem_positiveFibre :
    f ∈ positiveFibre S K A ↔ (∀ i, (f i).sum = S i ∧ (f i).card = K i ∧
      ∀ x ∈ f i, 0 < x) ∧ ∀ a ∈ triangle ι, entry f a = A a := by
  rw [positiveFibre, mem_filter, mem_positiveTuples]

abbrev fitsShift (S K : ι → ℕ) (A : ι × ι → ℕ) (h : ι → ℕ) :=
  (∀ i, h i ≤ S i ∧ h i ≤ K i) ∧
    ∀ a ∈ triangle ι, newPairs (K-h) h a ≤ A a

def ones (f : ι → Multiset ℕ) (i : ι) := (f i).count 1

def choices (b h : ι → ℕ) := ∏ i, (b i).choose (h i)

noncomputable def markedCell (S K : ι → ℕ) (A : ι × ι → ℕ) (h : ι → ℕ) :=
  if fitsShift S K A h then
    choices S h * positiveCell (S-h) (K-h) (A-newPairs (K-h) h)
  else 0

private theorem insert_mem (fit : fitsShift S K A h)
    (hf : f ∈ positiveFibre (S-h) (K-h) (A-newPairs (K-h) h)) :
    insertOnes h f ∈ positiveFibre S K A ∧ ∀ i, h i ≤ ones (insertOnes h f) i := by
  obtain ⟨parts, entries⟩ := mem_positiveFibre.mp hf
  refine ⟨mem_positiveFibre.mpr ⟨fun i => ?_, fun a ha => ?_⟩, fun i => ?_⟩
  · obtain ⟨hs, hk, pos⟩ := parts i
    have p := pad_ones_mem (h i) (mem_partitions.mpr ⟨hs, pos⟩)
    rw [Pi.sub_apply, Nat.add_sub_of_le (fit.1 i).1] at p
    obtain ⟨hs', pos'⟩ := mem_partitions.mp p
    exact ⟨hs', by rw [insertOnes, card_pad, hk, Pi.sub_apply,
      Nat.add_sub_of_le (fit.1 i).2], pos'⟩
  · rw [entry_insertOnes (fun i => (parts i).2.1), entries a ha, Pi.sub_apply,
      Nat.sub_add_cancel (fit.2 a ha)]
  · rw [ones, insertOnes, count_ones]
    exact Nat.le_add_right _ _

private theorem remove_mem (hf : f ∈ positiveFibre S K A) (marks : ∀ i, h i ≤ ones f i) :
    fitsShift S K A h ∧ ∃ g ∈ positiveFibre (S-h) (K-h) (A-newPairs (K-h) h),
      insertOnes h g = f := by
  let g i := f i - Multiset.replicate (h i) 1
  have back : insertOnes h g = f := by
    funext i
    exact add_tsub_cancel_of_le (Multiset.le_count_iff_replicate_le.mp (marks i))
  obtain ⟨parts, entries⟩ := mem_positiveFibre.mp hf
  rw [← back] at parts entries
  have dims (i : ι) : h i + (g i).sum = S i ∧ h i + (g i).card = K i := by
    simpa only [insertOnes, sum_pad, one_mul, card_pad] using
      And.intro (parts i).1 (parts i).2.1
  have counts (i : ι) : (g i).card = (K-h) i := by
    rw [Pi.sub_apply, ← (dims i).2, Nat.add_sub_cancel_left]
  have eq (a) (ha : a ∈ triangle ι) : entry g a + newPairs (K-h) h a = A a :=
    (entry_insertOnes counts h a).symm.trans (entries a ha)
  refine ⟨⟨fun i => ?_, fun a ha => ?_⟩, g, mem_positiveFibre.mpr
    ⟨fun i => ?_, fun a ha => ?_⟩, back⟩
  · have := dims i
    omega
  · rw [← eq a ha]
    exact Nat.le_add_left _ _
  · refine ⟨?_, counts i, fun x hx => (parts i).2.2 x (Multiset.mem_add.mpr (.inr hx))⟩
    rw [Pi.sub_apply, ← (dims i).1, Nat.add_sub_cancel_left]
  · rw [Pi.sub_apply, ← eq a ha, Nat.add_sub_cancel]

omit [LinearOrder ι] in
theorem choices_zero {b h : ι → ℕ} (bad : ¬∀ i, h i ≤ b i) : choices b h = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp bad
  exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.mp hi))

theorem markedCell_eq (S K : ι → ℕ) (A : ι × ι → ℕ) (h : ι → ℕ) :
    markedCell S K A h = ∑ f ∈ positiveFibre S K A, choices (ones f) h * ∏ i, M (S i) (f i) := by
  let fibre := (positiveFibre S K A).filter fun f => ∀ i, h i ≤ ones f i
  have restrict :
      (∑ f ∈ fibre, choices (ones f) h * ∏ i, M (S i) (f i)) =
        ∑ f ∈ positiveFibre S K A, choices (ones f) h * ∏ i, M (S i) (f i) := by
    refine sum_subset (filter_subset _ _) fun f hf out => ?_
    rw [choices_zero (fun ok => out (mem_filter.mpr ⟨hf, ok⟩)), zero_mul]
  rw [← restrict, markedCell]
  split
  next fit =>
    rw [positiveCell, mul_sum]
    apply sum_nbij (insertOnes h)
    · exact fun _ hg => mem_filter.mpr (insert_mem fit hg)
    · intro g _ g' _ eq
      exact funext fun i => add_left_cancel (congrFun eq i)
    · intro f hf
      obtain ⟨hf, marks⟩ := mem_filter.mp hf
      exact (remove_mem hf marks).2
    · intro g hg
      rw [choices, choices, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      obtain ⟨hs, _, pos⟩ := (mem_positiveFibre.mp hg).1 i
      have eq := mark_ones (h i) (mem_partitions.mpr ⟨hs, pos⟩)
      simp only [Pi.sub_apply, Nat.add_sub_of_le (fit.1 i).1] at eq
      exact eq
  next bad =>
    have empty : fibre = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨hf, marks⟩ := mem_filter.mp hf
      exact bad (remove_mem hf marks).1
    rw [empty, sum_empty]

end GraphCounting.Wilf.Markers
