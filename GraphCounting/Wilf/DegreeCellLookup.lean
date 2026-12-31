module

public import GraphCounting.Wilf.DegreePatternParts
public import GraphCounting.Wilf.DegreeColumnLegal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Reading a strip edge from the full pattern word

Each key identifies a column and its block of rows. Read the mask
from the corresponding slice, placing a singleton in row zero. The
sign of the block determines whether a mark represents an edge or
a nonedge. Either endpoint may be the row vertex.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip

def cellHit (n a : ℕ) (h : Header) (u keys : List ℕ) (i j key r : ℕ) : Bool :=
  let B := keyBlock n a h key
  let x := B.2.getD r 0
  let y := key % n
  let mark := completeMark a (piece u (a+1) (keys.idxOf key)) r
  decide ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) && decide (mark ≠ B.1)

def recoverCell (n a : ℕ) (h : Header) (u : List ℕ) (i j : ℕ) : Bool :=
  let keys := columnKeys n a h
  keys.any fun key => (List.range a).any (cellHit n a h u keys i j key)

section Correctness

open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (P : Pattern b.2 a)

/-- The complete word supplies all a+1 letters at every column key. -/
theorem columnPiece_eq (c : AllColumns b.2 a) :
    piece (numericWord b ha P) (a+1) ((orderedColumns b.2 ha).idxOf c) =
      columnDigits (P.1 c.1 c.2) := by
  have part := ((word_parts_iff b ha P _).mp List.take_length).1 c
  rw [part.piece_eq (columnDigits_length _)]
  apply List.take_of_length_le
  rw [columnDigits_length,numericWord_length]
  have index := List.idxOf_lt_length_of_mem
    (show c ∈ orderedColumns b.2 ha from mem_inKeyOrder _ _)
  have endAt := Nat.mul_le_mul_right (a+1) index
  rw [Nat.succ_mul,orderedColumns,length_inKeyOrder] at endAt
  have bound := length_bound (side := b.2) ha
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at bound
  unfold orderedColumns
  omega

include ha in
private theorem completed_symbol (s : Symbol a) :
    symbol (completedMask a (columnDigits s)) = s := by
  have accepted := accepts_completion ha s (a+1)
  rw [List.take_of_length_le (columnDigits_length _).le,headPrefix_iff] at accepted
  rw [List.take_of_length_le List.length_ofFn.le,
    List.take_of_length_le List.length_ofFn.le] at accepted
  exact letters_injective (List.ofFn_injective accepted)

theorem completeMark_iff (B : Block b.2 a) (v : Column B) (r : Fin a) :
    completeMark a (columnDigits (P.1 B v)) r.val = true ↔
      r ∈ mask P (fun _ _ => ⟨0,ha⟩) B v := by
  cases sym : P.1 B v with
  | none =>
    rw [mask_star (fun _ _ => ⟨0,ha⟩) B ⟨v,sym⟩]
    simp [completeMark,columnDigits_eq,head,letterCode,← Fin.val_inj]
  | some m =>
    rw [mask_full _ B sym]
    have eq := completed_symbol ha (some m)
    unfold symbol at eq
    split at eq
    · contradiction
    have same := congrArg Subtype.val (Option.some.inj eq)
    rw [← same]
    simp [completedMask]

private theorem mark_ne (mark side : Bool) :
    mark ≠ side ↔ (mark = true ↔ side = false) := by
  cases mark <;> cases side <;> decide

private theorem cellHit_iff {i j : Fin n} (ne : i ≠ j) (c : AllColumns b.2 a) (r : Fin a) :
    cellHit n a (header b) (numericWord b ha P) (columnKeys n a (header b))
      i.val j.val (columnKey ha c) r.val = true ↔
      cellOrbit (c,r) = pairClass (Table.rep b.1) i j ne ∧
        edgeBits (⟨P,fun _ _ => ⟨0,ha⟩⟩ : Record b.2 a) (cellOrbit (c,r)) := by
  have keys : columnKeys n a (header b) = (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  simp only [cellHit,keyBlock_eq b ha,rowLabel,columnKey_mod,keys,
    index_map (columnKey_injective (side := b.2) ha),columnPiece_eq,
    Bool.and_eq_true,decide_eq_true_eq,mark_ne,completeMark_iff b ha,Fin.val_inj]
  obtain ⟨B,v⟩ := c
  rw [bits_cell]
  apply and_congr_left'
  rw [cellOrbit,pairClass_eq_iff]
  simp only [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (on_side B r).1,
    Equiv.Perm.pow_apply_eq_self_of_apply_eq_self v.property.1,exists_const]

theorem recoverCell_iff {i j : Fin n} (ne : i ≠ j) :
    recoverCell n a (header b) (numericWord b ha P) i.val j.val = true ↔
      ∃ c : Cell b.2 a, cellOrbit c = pairClass (Table.rep b.1) i j ne ∧
        edgeBits (⟨P,fun _ _ => ⟨0,ha⟩⟩ : Record b.2 a) (cellOrbit c) := by
  have keys : columnKeys n a (header b) = (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  simp only [recoverCell,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨key,mem,r,lt,ok⟩
    rw [keys,List.mem_map] at mem
    obtain ⟨c,_,rfl⟩ := mem
    exact ⟨(c,⟨r,lt⟩),(cellHit_iff b ha P ne c ⟨r,lt⟩).mp ok⟩
  · rintro ⟨⟨c,r⟩,hit⟩
    refine ⟨columnKey ha c,?_,r.val,r.isLt,(cellHit_iff b ha P ne c r).mpr hit⟩
    rw [keys]
    exact List.mem_map.mpr ⟨c,mem_inKeyOrder _ _,rfl⟩

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n a i j key r : X → ℕ}
    {h : X → Header} {u keys : X → List ℕ}

theorem cellHit_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hl : ComputableInPolyTime keys src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary)
    (hk : ComputableInPolyTime key src encUnary) (hr : ComputableInPolyTime r src encUnary) :
    ComputableInPolyTime (fun x => cellHit (n x) (a x) (h x) (u x) (keys x)
      (i x) (j x) (key x) (r x)) src encBool := by
  have block := keyBlock_time hn ha hh hk
  have x := listGetDWithInput block.snd' hr 0
  have y := unary_mod' hk hn
  have forward := decide_and (unary_beq x hi) (unary_beq y hj)
  have backward := decide_and (unary_beq x hj) (unary_beq y hi)
  have width := unary_add' ha (const 1)
  have start := unary_mul' (idxOfWithInput hl hk) width
  have segment := listTakeWithInput (listDropWithInput hu start) width
  have mark := completeMark_time ha segment hr
  exact bool_and' (decide_or forward backward) (decide_ne mark block.fst')

theorem recoverCell_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => recoverCell (n x) (a x) (h x) (u x) (i x) (j x))
      src encBool := by
  have keys := columnKeys_time hn ha hh
  apply anyWithInput keys
  apply anyWithInput (range.comp (ha.comp (fst src encUnary)))
  have p := fst (encProd src encUnary) encUnary
  exact cellHit_time (hn.comp p.fst') (ha.comp p.fst') (hh.comp p.fst') (hu.comp p.fst')
    (keys.comp p.fst') (hi.comp p.fst') (hj.comp p.fst') p.snd' (snd _ encUnary)

end GraphCounting.Wilf.Degrees.Reserve.Machine
