module

public import GraphCounting.Wilf.DegreeScanPositions
public import GraphCounting.Wilf.DegreeScanRank
public import GraphCounting.Wilf.DegreeLexCorrect
public import GraphCounting.Wilf.DegreeReserveInjection

/-! # Computing the later assignments from a realized pattern

One realization suffices to count and unrank, whether or not the
realization passes. Subtracting its singleton marks leaves precisely
the row data of the pattern. Ranking uses the observed word as well.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost Layout
open scoped Classical

attribute [local instance] slotOrder

variable {n s T a k d : ℕ} (p : Params n s T a k d)
  (R : Record (Layout.side n d) a) {bits : List Bool} (len : bits.length = n)

include p

theorem scanWord_eq :
    scanWord n s a d (drawing R) =
      (slots R.1 p.initial).map (fun u => (R.2 u.1.val u.2).val) := by
  rw [scanWord,scan_eq p R,List.map_map]
  apply List.map_congr_left
  intro u _
  simp [marked_eq p R]

private theorem used_hits (B : LaterBlock p.initial) (i : Fin a) :
    used (positions (scan n s a d (drawing R)) B.val.2.val)
      (scanWord n s a d (drawing R)) i.val = hits (R.2 B.val) i := by
  rw [scan_eq p R,used,(positions_indexed p R.1 B).length_filter,hits,scanWord_eq p R]
  apply congrArg card
  apply filter_congr
  intro v _
  have lt := index_lt (P := R.1) (I := p.initial) ⟨B,v⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.length_map,true_and,lt]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using lt),
    List.getElem_map,index_get,Fin.val_inj]

private theorem row_degree (B : Block (Layout.side n d) a) (i : Fin a) :
    (realize (Layout.side n d) a R).val.degree (vertex B i) =
      baseMarks R.1 (row B i) + hits (R.2 B) i := by
  rw [← degree_at (c := row B i) (realize (Layout.side n d) a R).property rfl]
  have h := degree_row R.1 R.2 B i
  have low := (on_side B i).2.trans (p.block_low B)
  simpa only [degreeAt,low,charge,Bool.false_eq_true,ite_false] using h

theorem scanStrip_describes (B : LaterBlock p.initial) :
    Describes R.1 B (scanStrip n s a d (drawing R) B.val.2.val) := by
  constructor
  · simp only [scanStrip,scan_eq p R]
    exact positions_indexed p R.1 B
  · simp only [scanStrip,List.length_map,List.length_range]
  intro i
  simp only [scanStrip]
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_range] using i.isLt),
    List.getElem_map,List.getElem_range,← p.block_label B.val i,used_hits p R B i]
  rw [drawing,degree_eq,row_degree p R,Nat.add_sub_cancel]
  exact Prod.ext (p.block_low B.val).symm rfl

def scanCatalog :
    Catalog R.1 p.initial (Params.blockNumbers n s a d) (scanStrip n s a d (drawing R)) where
  distinct := Params.nodup_blockNumbers _ _ _ _
  number := p.laterEquiv
  entry B := by rw [p.laterEquiv_val]; exact scanStrip_describes p R B

include len

theorem boardCount_eq :
    boardCount bits n s a d (drawing R) = Nat.card (Later (allowedSet bits) R.1 p.initial) := by
  let i : Fin a := ⟨0,by have := p.height; omega⟩
  rw [boardCount,scanData,(scanCatalog p R).count_eq len (fixed := fun _ => False)
    (which := fun _ => i) (by simp) (by simp),prefixCount_eq]
  simp

theorem boardRank_eq {f : Passing (allowedSet bits) R.1} (eq : f.val = R.2) :
    boardRank bits n s a d (drawing R) =
      (ranks p (allowedSet bits) R.1 (tail p.initial f)).val := by
  have read : scanWord n s a d (drawing R) = letters (tail p.initial f) := by
    rw [scanWord_eq p R]
    simp only [letters,word,tail,eq]
  rw [boardRank,read]
  exact ((scanCatalog p R).counts len).rank_eq _

theorem boardUnrank_eq (j : Fin (Nat.card (Later (allowedSet bits) R.1 p.initial))) :
    boardUnrank bits n s a d (drawing R) j.val =
      letters ((ranks p (allowedSet bits) R.1).symm j) := by
  obtain ⟨l,rfl⟩ := (ranks p (allowedSet bits) R.1).surjective j
  rw [Equiv.symm_apply_apply,boardUnrank,scan_eq p R,List.length_map]
  exact ((scanCatalog p R).counts len).unrank_eq l (by have := p.height; omega)

end GraphCounting.Wilf.Degrees.Reserve.Machine
