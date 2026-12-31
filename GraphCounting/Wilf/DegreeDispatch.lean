module

public import GraphCounting.Wilf.DegreeCopyLabel

/-! # Selecting the signed-copy calculation

The stage determines which fields are meaningful. Require zero in
every unused field so that no copy has a second description.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def dispatch (z : Prepared) (t : Label) : ℤ :=
  let (stage,b,r,i,xs,w) := t
  let n := z.1.length
  let h := decodeHeader n b
  if stage = 0 then
    if checkHead n b && decide (xs = []) then gridScore z h r w i else 0
  else if stage = 1 then
    if checkHead n b && decide (w.length = 1) then
      checkedPatternScore z h xs (w.getD 0 0,r) i
    else 0
  else if r = 0 then
    if stage = 2 then
      if checkHead n b then rowScore z h xs w i else 0
    else if stage = 3 then
      if checkBlank n b then cycleScore z h xs w i else 0
    else if decide (stage = 4) && decide (b = nullHead n) then typeScore z xs w i
    else 0
  else 0

theorem dispatch_time {X : Type} {src : X ↪ List Bool} {z : X → Prepared} {t : X → Label}
    (hz : ComputableInPolyTime z src encPrepared) (ht : ComputableInPolyTime t src encLabel) :
    ComputableInPolyTime (fun x => dispatch (z x) (t x)) src encIntBin := by
  have n := length_bits.comp hz.fst'
  have stage := ht.fst'
  have b := ht.snd'.fst'
  have r := ht.snd'.snd'.fst'
  have i := ht.snd'.snd'.snd'.fst'
  have xs := ht.snd'.snd'.snd'.snd'.fst'
  have w := ht.snd'.snd'.snd'.snd'.snd'
  have h := decodeHeader_time n b
  have valid := checkHead_time n b
  have grid := (bool_and' valid (decide_eq' xs (const []))).ite
    (gridScore_time hz h r w i) (const 0)
  have pattern := (bool_and' valid (decide_eq' w.length_list' (const 1))).ite
    (checkedPatternScore_time hz h xs ((listGetDWithInput w (const 0) 0).prod r) i) (const 0)
  have row := valid.ite (rowScore_time hz h xs w i) (const 0)
  have cycle := (checkBlank_time n b).ite (cycleScore_time hz h xs w i) (const 0)
  have types := (bool_and' (decide_eq' stage (const 4)) (decide_eq' b (nullHead_time n))).ite
    (typeScore_time hz xs w i) (const 0)
  exact ite_decide (decide_eq' stage (const 0)) grid
    (ite_decide (decide_eq' stage (const 1)) pattern
      (ite_decide (decide_eq' r (const 0))
        (ite_decide (decide_eq' stage (const 2)) row
          (ite_decide (decide_eq' stage (const 3)) cycle types)) (const 0)))

open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

private theorem good {n : ℕ} (b : Table.Sides n) : checkHead n (headBits b) = true :=
  (checkHead_iff n _).mpr ⟨b,rfl⟩

private theorem blank {n : ℕ} (s : Shape n) :
    checkBlank n (headBits (CycleJoin.blank s)) = true :=
  (checkBlank_iff n _).mpr ⟨s,rfl⟩

theorem dispatch_label (c : p.network.Copy) :
    dispatch (bits,k,0) (label p c) = p.network.sign c := by
  rcases c with ⟨v,i⟩
  rcases v with v|v|v|v|v
  · simp only [label,stamp,Sum.elim,gridLabel,dispatch,good,decode_headBits,
      decide_true,Bool.and_self,ite_true]
    exact GridSplit.gridScore_copy p _ v _ _ rfl i
  · simp [label,stamp,Sum.elim,patternLabel,dispatch,good,decode_headBits]
    exact PatternJoin.checkedPatternScore_copy p _ _ _ rfl v _ rfl i
  · simp [label,stamp,Sum.elim,rowLabel,dispatch,good,decode_headBits]
    exact RowSplit.rowScore_copy p _ v _ _ rfl i
  · simp [label,stamp,Sum.elim,cycleLabel,dispatch,blank,decode_headBits]
    exact CycleJoin.cycleScore_copy p _ v _ _ rfl i
  · simp [label,stamp,Sum.elim,typeLabel,dispatch]
    exact TypeJoin.typeScore_copy p v _ _ rfl i

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
