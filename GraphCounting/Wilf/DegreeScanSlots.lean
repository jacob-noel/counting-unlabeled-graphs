module

public import GraphCounting.Wilf.DegreeScan

/-! # Recovering strip slots from the board

Every full block lies on the low side. Its marked rows in a later column
are precisely the neighbors read from the board. The singleton test
therefore enumerates the stars, already in the order used for ranking.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Reflection.Machine
open scoped Classical

attribute [local instance] slotOrder

/-- The matrix realized by a strip record with its own star assignments. -/
def drawing {n a d : ℕ} (R : Record (Layout.side n d) a) :=
  board (realize (Layout.side n d) a R).val

variable {n s T a k d : ℕ} (p : Layout.Params n s T a k d)
    (R : Record (Layout.side n d) a)

theorem tag_inj {P : Pattern (Layout.side n d) a} :
    Function.Injective (tag (P := P) (I := p.initial)) := by
  intro u v h
  apply key_inj
  simpa only [key,p.block_low,toLex_inj,Prod.mk.injEq,true_and,tag] using h

include p in
theorem marked_mem (B : Block (Layout.side n d) a) (c : Column B) (i : Fin a) :
    i.val ∈ marked a (drawing R) B.2.val c.val.val ↔
      i ∈ mask R.1 R.2 B c := by
  rw [marked,List.mem_filter,List.mem_range, and_iff_right i.isLt,
    ← p.block_label B i,drawing,read_board,decide_eq_true_eq]
  change orbitBits (realize (Layout.side n d) a R) (cellOrbit (⟨B,c⟩,i)) ↔ _
  rw [orbit_bits,bits_cell,iff_true_intro (p.block_low B),iff_true]

include p in
private theorem marked_length (B : Block (Layout.side n d) a) (c : Column B) :
    (marked a (drawing R) B.2.val c.val.val).length =
      (mask R.1 R.2 B c).card := by
  have eq : (marked a (drawing R) B.2.val c.val.val).toFinset =
      (mask R.1 R.2 B c).image Fin.val := by
    ext j
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro hj
      have lt := List.mem_range.mp (List.mem_filter.mp hj).1
      exact ⟨⟨j,lt⟩,(marked_mem p R B c ⟨j,lt⟩).mp hj,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (marked_mem p R B c i).mpr hi
  rw [← List.toFinset_card_of_nodup (show (marked a (drawing R) B.2.val
    c.val.val).Nodup from List.nodup_range.filter _), eq,
    card_image_of_injective _ Fin.val_injective]

theorem marked_eq (u : Slot R.1 p.initial) :
    marked a (drawing R) (tag u).1 (tag u).2 = [(R.2 u.1.val u.2).val] := by
  have length := marked_length p R u.1.val u.2.val
  rw [mask_star,card_singleton] at length
  have mem := (marked_mem p R u.1.val u.2.val (R.2 u.1.val u.2)).mpr
    (by rw [mask_star]; exact mem_singleton_self _)
  obtain ⟨i,eq⟩ := List.length_eq_one_iff.mp length
  rw [eq,List.mem_singleton] at mem
  exact eq.trans (congrArg (fun j => [j]) mem.symm)

private theorem scan_mem (G : Board) (j v : ℕ) :
    (j,v) ∈ scan n s a d G ↔ j ∈ Layout.Params.blockNumbers n s a d ∧
      v < n ∧ a*(j+1) ≤ v ∧ (marked a G j v).length = 1 := by
  simp only [scan,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,hj,_,hv,rfl,rfl⟩
    exact ⟨hj,hv⟩
  · rintro ⟨hj,hv⟩
    exact ⟨j,hj,v,hv,rfl,rfl⟩

private theorem scan_tags (j v : ℕ) :
    (j,v) ∈ scan n s a d (drawing R) ↔
      (j,v) ∈ (slots R.1 p.initial).map tag := by
  rw [scan_mem,List.mem_map]
  constructor
  · rintro ⟨hj,hv,bound,one⟩
    obtain ⟨B,hB⟩ := p.laterEquiv.surjective ⟨j,hj⟩
    have eq : B.val.2.val = j := (p.laterEquiv_val B).symm.trans (congrArg Subtype.val hB)
    subst j
    obtain ⟨c,hc⟩ := (p.column_iff B.val ⟨v,hv⟩).mpr bound
    have val : c.val.val = v := congrArg Fin.val hc
    rw [← val,marked_length p R] at one
    have star : R.1.1 B.val c = none := by
      rw [← symbol_mask _ R.2]
      simp [symbol,one]
    exact ⟨⟨B,⟨c,star⟩⟩,by simp [slots],Prod.ext rfl val⟩
  · rintro ⟨u,_,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine ⟨(p.laterEquiv u.1).property,u.2.val.val.isLt,
      (p.column_iff u.1.val u.2.val.val).mp ⟨u.2.val,rfl⟩,?_⟩
    exact congrArg List.length (marked_eq p R u)

private def before (x y : ℕ × ℕ) := toLex x < toLex y

private theorem scan_order (G : Board) : (scan n s a d G).Pairwise before := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro j _
    apply List.pairwise_map.mpr
    exact (List.pairwise_lt_range.filter _).imp fun h => Prod.Lex.right j h
  · apply (Layout.Params.pairwise_blockNumbers n s a d).imp
    intro j k lt x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.left v w lt

private theorem tag_order : ((slots R.1 p.initial).map tag).Pairwise before := by
  apply List.pairwise_map.mpr
  apply (sortedLT_sort _).pairwise.imp
  intro u v lt
  change key u < key v at lt
  rw [key,key,Prod.Lex.toLex_lt_toLex] at lt
  simpa only [p.block_low,lt_self_iff_false,false_or,true_and,tag,before] using lt

theorem scan_eq :
    scan n s a d (drawing R) = (slots R.1 p.initial).map tag := by
  let : Std.Irrefl before := ⟨fun x => lt_irrefl (toLex x)⟩
  let : Std.Antisymm before := ⟨fun _ _ h g => (lt_asymm h g).elim⟩
  exact (scan_order _).eq_of_mem_iff (tag_order p R) fun ⟨j,v⟩ => scan_tags p R j v

end GraphCounting.Wilf.Degrees.Reserve.Machine
