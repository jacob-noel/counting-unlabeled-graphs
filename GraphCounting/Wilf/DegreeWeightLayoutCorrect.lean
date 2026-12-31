module

public import GraphCounting.Wilf.DegreeWeightLayout
import Mathlib.Data.List.GetD

/-! # Agreement of the header scan with the strips of §11.2

On each side the filtered list is the increasing enumeration of the
fixed points. The labels in any one block therefore occur in the
prescribed row order. Block order is immaterial for their product.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip
open scoped Classical

variable {n a : ℕ} (b : Table.Sides n)

theorem header_image (v : Fin n) :
    (header b).1.getD v.val 0 = (Table.rep b.1 v).val := by
  simp only [header]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact v.isLt),List.getElem_ofFn]

theorem header_side (v : Fin n) :
    (header b).2.getD v.val false = b.2 (classOf (Table.rep b.1) v) := by
  simp only [header,Table.cycleWord]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact v.isLt),List.getElem_ofFn]
  rfl

theorem pointLabels_eq (s : Bool) :
    pointLabels n (header b) s =
      List.ofFn fun i => ((points b.2 s).orderEmbOfFin rfl i).val := by
  apply (List.pairwise_lt_range.filter _).eq_of_mem_iff
  · exact List.pairwise_ofFn.mpr fun _ _ lt => ((points b.2 s).orderEmbOfFin rfl).strictMono lt
  intro j
  rw [List.mem_filter,List.mem_range,List.mem_ofFn]
  constructor
  · rintro ⟨lt,h⟩
    let v : Fin n := ⟨j,lt⟩
    have mem : v ∈ points b.2 s := by
      rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,header_image b v,
        header_side b v] at h
      exact mem_filter.mpr ⟨mem_univ _,Fin.ext h.1,h.2⟩
    obtain ⟨i,hi⟩ := ((points b.2 s).orderIsoOfFin rfl).surjective ⟨v,mem⟩
    exact ⟨i,congrArg (fun t => t.val.val) hi⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨_,fixed,side⟩ := mem_filter.mp ((points b.2 s).orderEmbOfFin_mem rfl i)
    exact ⟨Fin.isLt _, by rw [header_image,header_side,fixed,side]; simp⟩

private def sideIndices (a : ℕ) (s : Bool) : List (Block b.2 a) :=
  List.ofFn fun j => ⟨s,j⟩

private theorem sideBlocks_eq (a : ℕ) (s : Bool) :
    sideBlocks n a (header b) s = (sideIndices b a s).map rowBlock := by
  simp only [sideBlocks,pointLabels_eq,List.length_ofFn,sideIndices,List.map_ofFn]
  apply Reflection.Machine.range_map
  intro j
  refine Prod.ext rfl ?_
  apply Reflection.Machine.range_map
  intro i
  have lt := (Insertion.Strip.position (side := b.2) (a := a) ⟨s,j⟩ i).isLt
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact lt),List.getElem_ofFn]
  rfl

private theorem sideIndices_nodup (a : ℕ) (s : Bool) : (sideIndices b a s).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j e
  exact eq_of_heq (Sigma.mk.inj e).2

private theorem indices_perm (a : ℕ) :
    (sideIndices b a false ++ sideIndices b a true).Perm (univ : Finset (Block b.2 a)).toList := by
  have disjoint : (sideIndices b a false ++ sideIndices b a true).Nodup := by
    refine List.nodup_append.mpr ⟨sideIndices_nodup b a false,sideIndices_nodup b a true,?_⟩
    intro x hx y hy eq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact Bool.false_ne_true (congrArg Sigma.fst eq)
  apply (List.perm_ext_iff_of_nodup disjoint (nodup_toList _)).mpr
  rintro ⟨s,i⟩
  rw [List.mem_append,mem_toList,iff_true_intro (mem_univ _),iff_true]
  cases s
  · exact Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · exact Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem rowBlocks_perm (a : ℕ) :
    (rowBlocks n a (header b)).Perm ((univ : Finset (Block b.2 a)).toList.map rowBlock) := by
  simpa only [rowBlocks,List.flatMap_cons,List.flatMap_nil,List.append_nil,sideBlocks_eq,
    List.map_append] using (indices_perm b a).map rowBlock

theorem isColumn_iff (B : Block b.2 a) (v : Fin n) :
    isColumn (header b) (rowBlock B) v.val = true ↔ ∃ c : Column B, c.val = v := by
  have after :
      ((rowBlock B).2.all fun i => decide (i < v.val)) = true ↔ ∀ i, vertex B i < v := by
    rw [List.all_eq_true]
    constructor
    · exact fun h i => of_decide_eq_true (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · intro h j hj
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
      exact decide_eq_true (h i)
  have higher (s t : Bool) : (decide (s = false) && t) = true ↔ s < t := by
    cases s <;> cases t <;> decide
  rw [isColumn,header_image,header_side,Bool.and_eq_true,decide_eq_true_eq,
    Fin.val_inj,Bool.or_eq_true,higher,Bool.and_eq_true,decide_eq_true_eq,after]
  exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨⟨w,h⟩,rfl⟩; exact h⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine
