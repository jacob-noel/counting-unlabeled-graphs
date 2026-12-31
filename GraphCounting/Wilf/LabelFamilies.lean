module

public import GraphCounting.Wilf.Labelling
public import GraphCounting.Wilf.LayerObservables

/-!
# Applying a label to a prime support

The product of an active singleton, pair or triple is a part of the
forced population. Thus a labelling of numerical parts induces an
ordinary labelling on these supports. Membership in a selected family
amounts to the resulting label lying in the indicated group.
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch

open Finset

variable {ι : Type} {n j : ℕ} {s : Finset ℕ} {I : Finset ι}

theorem product_mem_layer (h : s ∈ (active n).toFinset.powersetCard j) :
    (∏ p ∈ s, p) ∈ (layer j n : Multiset ℕ) := by
  rw [layer_multiset]
  exact Multiset.mem_map.mpr ⟨s, mem_val.mpr h, rfl⟩

theorem product_mem_allParts (hj : 1 ≤ j) (hj' : j ≤ 3)
    (h : s ∈ (active n).toFinset.powersetCard j) :
    (∏ p ∈ s, p) ∈ allParts n := by
  have mem := product_mem_layer h
  simp only [allParts, Multiset.mem_add]
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · rw [layer_one] at mem
    exact Or.inl (Or.inl (Or.inr mem))
  · exact Or.inl (Or.inr mem)
  · exact Or.inr mem

/-- The numerical part representing a support. -/
def supportPart (hj : 1 ≤ j) (hj' : j ≤ 3)
    (h : s ∈ (active n).toFinset.powersetCard j) : LayerPart n :=
  ⟨∏ p ∈ s, p, product_mem_allParts hj hj' h⟩

theorem mem_label_family (label : LayerPart n → ι)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (h : s ∈ (active n).toFinset.powersetCard j) :
    s ∈ family n j (packLabel label) I ↔ label (supportPart hj hj' h) ∈ I := by
  rw [family, mem_filter, and_iff_right h,
    mem_sum_packLabel_of_mem (product_mem_allParts hj hj' h)]
  rfl

/-- Every placed tuple supplies valid nontrivial cycle lengths. -/
theorem placed.large [Fintype ι] {tier : ι → Fin 4} {f : ι → Multiset ℕ}
    (place : placed n tier f) (i : ι) (x : ℕ) (hx : x ∈ f i) : 2 ≤ x := by
  apply allParts_large (n := n)
  rw [← place.total]
  exact Multiset.mem_sum.mpr ⟨i, mem_univ _, hx⟩

theorem placed.mem_family_label [Fintype ι] {tier : ι → Fin 4} {f : ι → Multiset ℕ}
    (place : placed n tier f) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (h : s ∈ (active n).toFinset.powersetCard j) :
    s ∈ family n j f I ↔ unpackLabel place.total (supportPart hj hj' h) ∈ I := by
  simpa only [pack_unpackLabel] using mem_label_family (I := I) (unpackLabel place.total) hj hj' h

end GraphCounting.Wilf.PrimeSearch
