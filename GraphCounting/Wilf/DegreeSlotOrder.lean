module

public import GraphCounting.Wilf.DegreeColumnOrder
public import GraphCounting.Wilf.DegreeOrbitOrder

/-! # The reading order of the pattern tree

We use label order for strips and columns, and the least upper-triangle
pair for each outside orbit. Each column has one head slot and a row
of bit slots. The unused bits are fixed, so all paths have the same
length even though different heads leave different suffixes free.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

section Ordered

variable {ι : Type} [Fintype ι] {key : ι → ℕ} (inj : Function.Injective key)

def inKeyOrder {ι : Type} [Fintype ι] {key : ι → ℕ} (inj : Function.Injective key) : List ι :=
  letI := LinearOrder.lift' key inj
  univ.sort (· ≤ ·)

@[simp] theorem mem_inKeyOrder (x : ι) : x ∈ inKeyOrder inj := by
  let _ := LinearOrder.lift' key inj
  simp [inKeyOrder]

@[simp] theorem length_inKeyOrder : (inKeyOrder inj).length = Fintype.card ι := by
  let _ := LinearOrder.lift' key inj
  simp [inKeyOrder]

theorem map_inKeyOrder :
    (inKeyOrder inj).map key = (univ.image key).sort (· ≤ ·) := by
  let _ := LinearOrder.lift' key inj
  have sorted : ((inKeyOrder inj).map key).Pairwise (· < ·) :=
    List.pairwise_map.mpr (sortedLT_sort (univ : Finset ι)).pairwise
  exact sorted.eq_of_mem_iff (sortedLT_sort _).pairwise fun i => by simp

end Ordered

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

abbrev Slots (side : Cycles σ → Bool) (a : ℕ) :=
  (AllColumns side a × Fin (a+1)) ⊕ Outside side a

def orderedColumns (side : Cycles σ → Bool) (ha : 0 < a) :=
  inKeyOrder (columnKey_injective (side := side) ha)

def orderedOutside (side : Cycles σ → Bool) (a : ℕ) :=
  inKeyOrder (key := fun o : Outside side a => orbitCode o.val)
    (orbitCode_injective.comp Subtype.val_injective)

def slotList (side : Cycles σ → Bool) (ha : 0 < a) : List (Slots side a) :=
  ((orderedColumns side ha).flatMap fun c => List.ofFn fun i => .inl (c,i)) ++
    (orderedOutside side a).map Sum.inr

theorem slotList_length (ha : 0 < a) :
    (slotList side ha).length = Fintype.card (Slots side a) := by
  simp only [slotList,List.length_append,List.length_flatMap,List.length_ofFn,List.map_const',
    List.sum_replicate,smul_eq_mul,List.length_map,orderedColumns,orderedOutside,
    length_inKeyOrder,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]

theorem mem_slotList (ha : 0 < a) (s : Slots side a) : s ∈ slotList side ha := by
  rcases s with ⟨c,i⟩ | o
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨c,mem_inKeyOrder _ _,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨o,mem_inKeyOrder _ _,rfl⟩)

end GraphCounting.Wilf.Insertion.Strip
