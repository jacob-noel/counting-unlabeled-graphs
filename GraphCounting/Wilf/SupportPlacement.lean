module

public import GraphCounting.Wilf.SupportVertices
import Mathlib.Algebra.BigOperators.Fin

/-! # Placement as a pointwise condition

The forced population has no repeated parts. Hence the four multiset
equations defining placement are equivalent to assigning each numerical
part a label of the right tier. The zeroth tier has one possible colour.
-/

@[expose] public section

namespace GraphCounting.Wilf.Support

open PrimeSearch Finset

variable {n : ℕ} {A : Fin 4 → Type} [∀ j, Fintype (A j)]

/-- Auxiliary primes on tier zero and prime products elsewhere. -/
def pieces (n : ℕ) (j : Fin 4) : Multiset ℕ :=
  if j = 0 then (lower n : Multiset ℕ) else (layer j.val n : Multiset ℕ)

theorem pieces_sum (n : ℕ) : ∑ j, pieces n j = allParts n := by
  rw [Fin.sum_univ_four]
  simp [pieces, allParts, layer_one]

private theorem pieces_eq (h : Placed n A) (j : Fin 4) :
    ∑ i ∈ group (tier A) j, packLabel h.val i = pieces n j := by
  rcases eq_or_ne j 0 with rfl | hj
  · exact h.property.1
  · rw [pieces, ite_eq_right hj]
    exact h.property.layer_eq (Fin.pos_of_ne_zero hj)

theorem placed_tier (h : Placed n A) (j : Fin 4) (x : LayerPart n)
    (hx : x.val ∈ pieces n j) : (h.val x).1 = j := by
  rw [← pieces_eq h j] at hx
  exact (mem_filter.mp ((mem_sum_packLabel_of_mem x.property).mp hx)).2

theorem placed_of_tier (l : LayerPart n → Colour A)
    (ok : ∀ j, ∀ x : LayerPart n, x.val ∈ pieces n j → (l x).1 = j) :
    placed n (tier A) (packLabel l) := by
  let classes := fun j => ∑ i ∈ group (tier A) j, packLabel l i
  have total : ∑ j, classes j = allParts n :=
    (sum_fiberwise_of_maps_to (g := tier A) (fun _ _ => mem_univ _) _).trans (sum_packLabel l)
  have sub (j : Fin 4) (_ : j ∈ univ) : pieces n j ≤ classes j := by
    have included : pieces n j ≤ allParts n := by
      rw [← pieces_sum]
      exact single_le_sum (f := pieces n) (fun _ _ => Multiset.zero_le _) (mem_univ j)
    apply (Multiset.le_iff_subset (Multiset.nodup_of_le included (allParts_nodup n))).mpr
    intro x hx
    have h := Multiset.mem_of_le included hx
    exact (mem_sum_packLabel_of_mem h).mpr (mem_filter.mpr ⟨mem_univ _, ok j ⟨x,h⟩ hx⟩)
  have eq (j) := ((sum_eq_sum_iff_of_le sub).mp ((pieces_sum n).trans total.symm) j
    (mem_univ _)).symm
  exact ⟨eq 0, (eq 1).trans (layer_one n), eq 2, eq 3⟩

variable {V : Type} (e : Coordinates V n)

theorem placed_part (l : Placed n A) {j : Fin 4} (hj : 0 < j) (s : Cell V j) :
    (l.val (part e hj s)).1 = j :=
  placed_tier l j _ (by rw [pieces, ite_eq_right hj.ne']; exact part_layer e hj s)

/-- Compare both labellings only at positive layers. -/
def Agrees (a : Assignment V A) (l : Placed n A) : Prop :=
  ∀ j, ∀ hj : 0 < j, ∀ s : Cell V j, l.val (part e hj s) = ⟨j,a j s⟩

variable [Unique (A 0)]

omit [∀ j, Fintype (A j)] in
/-- The auxiliary primes have no independent labels. -/
theorem colour_zero {b : Colour A} (h : b.1 = 0) : b = ⟨0,default⟩ := by
  rcases b with ⟨j,b⟩
  change j = 0 at h
  subst j
  rw [Subsingleton.elim b default]

theorem Agrees.unique_label {a : Assignment V A} {l l' : Placed n A}
    (h : Agrees e a l) (h' : Agrees e a l') : l = l' := by
  apply Subtype.ext
  funext x
  have hx := Multiset.mem_of_le (pieces_sum n).ge x.property
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hx
  rcases eq_or_ne j 0 with rfl | hpos
  · exact (colour_zero (placed_tier l 0 x hj)).trans (colour_zero (placed_tier l' 0 x hj)).symm
  · rw [pieces, ite_eq_right hpos] at hj
    obtain ⟨s, rfl⟩ := exists_part e (Fin.pos_of_ne_zero hpos) hj
    exact (h _ _ s).trans (h' _ _ s).symm

theorem Agrees.unique_assignment {a a' : Assignment V A} {l : Placed n A}
    (h : Agrees e a l) (h' : Agrees e a' l) : a = a' := by
  funext j s
  rcases eq_or_ne j 0 with rfl | hj
  · exact Subsingleton.elim _ _
  · have hpos := Fin.pos_of_ne_zero hj
    exact eq_of_heq (Sigma.mk.inj ((h j hpos s).symm.trans (h' j hpos s))).2

end GraphCounting.Wilf.Support
