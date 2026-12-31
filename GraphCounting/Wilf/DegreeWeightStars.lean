module

public import GraphCounting.Wilf.DegreeWeightMarks
public import GraphCounting.Wilf.DegreeWeightLayoutCorrect

/-! # Singleton columns and the standard realization

The labels in the scan index the stars bijectively. We use this once
to recognize the unique matrix for a position and again to subtract
the occupancy of each row.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost
open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (R : Record b.2 a) (B : Block b.2 a)

theorem starColumns_iff (v : ℕ) :
    v ∈ starColumns n (header b) (matrixOf R) (rowBlock B) ↔
      ∃ c : Stars R.1 B, c.val.val.val = v := by
  rw [starColumns,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨lt,hv,one⟩
    obtain ⟨c,eq⟩ := (isColumn_iff b B ⟨v,lt⟩).mp hv
    exact ⟨⟨c,(columnMarks_size R B c).mp (by rw [eq]; exact one)⟩,congrArg Fin.val eq⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c.val.val.isLt,(isColumn_iff b B _).mpr ⟨c.val,rfl⟩,
      (columnMarks_size R B c.val).mpr c.property⟩

theorem starColumns_indexed :
    Indexed (starColumns n (header b) (matrixOf R) (rowBlock B))
      (fun c : Stars R.1 B => c.val.val.val) := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _)
    ((nodup_toList _).map ?_)).mpr
  · intro v
    simp only [List.mem_map,mem_toList,mem_univ,true_and]
    exact starColumns_iff b R B v
  · intro c d eq
    exact Subtype.ext (Subtype.ext (Fin.ext eq))

theorem starColumns_length :
    (starColumns n (header b) (matrixOf R) (rowBlock B)).length =
      Fintype.card (Stars R.1 B) := by
  rw [(starColumns_indexed b R B).length_eq,List.length_map,length_toList,card_univ]

theorem rowBlocks_mem (D : RowBlock) :
    D ∈ rowBlocks n a (header b) ↔ ∃ B : Block b.2 a, rowBlock B = D := by
  rw [(rowBlocks_perm b a).mem_iff]
  simp

theorem firstRows_iff (ha : 0 < a) :
    firstRows n (header b) (matrixOf R) (rowBlocks n a (header b)) = true ↔
      R.2 = fun _ _ => ⟨0,ha⟩ := by
  simp only [firstRows,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext D v
    have e := h _ ((rowBlocks_mem b _).mpr ⟨D,rfl⟩)
      _ ((starColumns_iff b R D _).mpr ⟨v,rfl⟩)
    rw [columnMarks_star,List.singleton_inj] at e
    exact Fin.ext e
  · intro h D hD v hv
    obtain ⟨C,rfl⟩ := (rowBlocks_mem b D).mp hD
    obtain ⟨c,rfl⟩ := (starColumns_iff b R C v).mp hv
    rw [columnMarks_star,h]

theorem stripRows_get (i : Fin a) :
    (stripInput n (header b) (matrixOf R) (rowBlock B)).2.getD i.val (false,0) =
      (B.1,baseMarks R.1 (row B i)) := by
  have used_here :
      ((starColumns n (header b) (matrixOf R) (rowBlock B)).filter
        fun v => decide (columnMarks (matrixOf R) (rowBlock B) v = [i.val])).length =
        hits (R.2 B) i := by
    rw [(starColumns_indexed b R B).length_filter,hits]
    apply congrArg card
    apply filter_congr
    intro v _
    simp only [decide_eq_true_eq,columnMarks_star,List.singleton_inj,Fin.val_inj]
  have size : (rowBlock B).2.length = a := List.length_ofFn
  simp only [stripInput,stripRows,size]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map,List.length_range]; exact i.isLt),
    List.getElem_map,List.getElem_range,rowLabel,used_here]
  change (B.1,charge n B.1 _ - _) = _
  rw [rowCharge,Nat.add_sub_cancel]

end GraphCounting.Wilf.Degrees.Reserve.Machine
