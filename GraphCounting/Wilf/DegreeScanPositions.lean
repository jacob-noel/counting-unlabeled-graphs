module

public import GraphCounting.Wilf.DegreeScanData
public import GraphCounting.Wilf.DegreeScanSlots
public import GraphCounting.Wilf.DegreeStripCorrect

/-! # Global positions belonging to one strip

A slot tag gives the block number and the column label. Keeping the
positions with a specified block number therefore visits each star
of that block once, with its original index in the full word.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Layout Finset Insertion Insertion.Strip
open scoped Classical

attribute [local instance] slotOrder

variable {n s T a k d : ℕ} (p : Params n s T a k d)
  (P : Pattern (Layout.side n d) a) (B : LaterBlock p.initial)

private theorem tag_block (u : Slot P p.initial) :
    (tag u).1 = B.val.2.val ↔ ∃ v : Stars P B.val, (⟨B,v⟩ : Slot P p.initial) = u := by
  obtain ⟨C,v⟩ := u
  constructor
  · intro eq
    have same : C = B := Subtype.ext (p.block_ext eq)
    subst C
    exact ⟨v,rfl⟩
  · rintro ⟨w,h⟩
    rw [← h]
    rfl

theorem positions_indexed :
    Indexed (positions ((slots P p.initial).map tag) B.val.2.val)
      (fun v : Stars P B.val => index (P := P) (I := p.initial) ⟨B,v⟩) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    ((nodup_toList _).map ?_)).mpr
  · intro i
    rw [List.mem_filter,List.mem_range,List.length_map,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨lt,eq⟩
      rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]),List.getElem_map] at eq
      obtain ⟨v,hv⟩ := (tag_block p P B _).mp eq
      refine ⟨v,by simp,?_⟩
      rw [hv,index]
      have nd : (slots P p.initial).Nodup := sort_nodup _ _
      exact nd.idxOf_getElem i lt
    · rintro ⟨v,_,rfl⟩
      refine ⟨index_lt _,?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact index_lt _),
        List.getElem_map,index_get]
      rfl
  · intro v w eq
    exact eq_of_heq (Sigma.mk.inj (index_inj eq)).2

end GraphCounting.Wilf.Degrees.Reserve.Machine
