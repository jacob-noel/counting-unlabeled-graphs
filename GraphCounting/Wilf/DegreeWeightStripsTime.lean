module

public import GraphCounting.Wilf.DegreeWeightStrips
public import GraphCounting.Wilf.DegreeWeightLayoutTime
public import GraphCounting.Wilf.DegreeScanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Polynomial bit time for the two-sided strip calculation

We read the stars and remove their marks from the row totals. The
integer recurrence then starts with the empty prefix, so every star
is free. The vertices outside full blocks need only their degree tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool}
    {n v : X → ℕ} {h : X → Header} {G : X → Board} {B : X → RowBlock}
    {blocks : X → List RowBlock} {stars : X → List ℕ} {bits : X → List Bool}

theorem columnMarks_time (hG : ComputableInPolyTime G src encBoard)
    (hB : ComputableInPolyTime B src encRowBlock) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => columnMarks (G x) (B x) (v x)) src (encList encUnary) := by
  apply filterWithInput (range.comp hB.snd'.length_list')
  have p := fst src encUnary
  have row := listGetDWithInput (hB.snd'.comp p) (snd src encUnary) 0
  have entry := read_time (hG.comp p) row (hv.comp p)
  exact bool_not.comp (decide_eq' entry (hB.fst'.comp p))

theorem starColumns_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hB : ComputableInPolyTime B src encRowBlock) :
    ComputableInPolyTime (fun x => starColumns (n x) (h x) (G x) (B x))
      src (encList encUnary) := by
  apply filterWithInput (range.comp hn)
  have p := fst src encUnary
  have col := snd src encUnary
  have marks := columnMarks_time (hG.comp p) (hB.comp p) col
  exact bool_and' (isColumn_time (hh.comp p) (hB.comp p) col)
    (decide_eq' marks.length_list' (const 1))

theorem firstRows_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hblocks : ComputableInPolyTime blocks src (encList encRowBlock)) :
    ComputableInPolyTime (fun x => firstRows (n x) (h x) (G x) (blocks x)) src encBool := by
  apply allWithInput hblocks
  have p := fst src encRowBlock
  apply allWithInput (starColumns_time (hn.comp p) (hh.comp p) (hG.comp p) (snd src encRowBlock))
  have q := fst (encProd src encRowBlock) encUnary
  exact decide_eq' (columnMarks_time (hG.comp q.fst') q.snd' (snd _ encUnary)) (const [0])

theorem stripRows_time (hn : ComputableInPolyTime n src encUnary)
    (hG : ComputableInPolyTime G src encBoard) (hB : ComputableInPolyTime B src encRowBlock)
    (hstars : ComputableInPolyTime stars src (encList encUnary)) :
    ComputableInPolyTime (fun x => stripRows (n x) (G x) (B x) (stars x))
      src (encList (encProd encBool encUnary)) := by
  apply mapWithInput (range.comp hB.snd'.length_list')
  have p := fst src encUnary
  have side := hB.fst'.comp p
  have row := listGetDWithInput (hB.snd'.comp p) (snd src encUnary) 0
  have d := degree_time (hn.comp p) (hG.comp p) row
  have marks := side.ite (unary_sub' (unary_sub' (hn.comp p) (const 1)) d) d
  refine side.prod (unary_sub' marks ?_)
  apply length_list'
  apply filterWithInput (hstars.comp p)
  have q := fst (encProd src encUnary) encUnary
  have col := columnMarks_time (hG.comp q.fst') (hB.comp q.fst') (snd _ encUnary)
  exact decide_eq' col (cons' q.snd' (const []))

theorem stripInput_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hB : ComputableInPolyTime B src encRowBlock) :
    ComputableInPolyTime (fun x => stripInput (n x) (h x) (G x) (B x)) src encStrip := by
  have cols := starColumns_time hn hh hG hB
  exact cols.prod (stripRows_time hn hG hB cols)

theorem otherPass_time (hbits : ComputableInPolyTime bits src encBits)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hblocks : ComputableInPolyTime blocks src (encList encRowBlock)) :
    ComputableInPolyTime (fun x => otherPass (bits x) (h x) (G x) (blocks x)) src encBool := by
  have mask := bitsToList.comp hbits
  apply allWithInput (range.comp mask.length_list')
  have p := fst src encUnary
  have v := snd src encUnary
  apply bool_or'
  · apply anyWithInput (hblocks.comp p)
    have q := fst (encProd src encUnary) encRowBlock
    apply anyWithInput (snd (encProd src encUnary) encRowBlock).snd'
    exact decide_eq' (snd _ encUnary) (q.snd'.comp (fst _ encUnary))
  · have size := mask.length_list'.comp p
    have d := degree_time size (hG.comp p) v
    have high := unary_lt' (unary_div' (unary_sub' size (const 1)) (const 2)) d
    have side := listGetDWithInput ((bitsToList.comp hh.snd').comp p) v false
    exact bool_and' (listGetDWithInput (mask.comp p) d false) (decide_eq' high side)

theorem patternValue_time (hbits : ComputableInPolyTime bits src encBits)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hblocks : ComputableInPolyTime blocks src (encList encRowBlock)) :
    ComputableInPolyTime (fun x => patternValue (bits x) (h x) (G x) (blocks x)) src encNat := by
  have ok := otherPass_time hbits hh hG hblocks
  refine binary_mul' (count_time hbits ?_ (const [])) (ok.ite (const 1) (const 0))
  apply mapWithInput hblocks
  have p := fst src encRowBlock
  exact stripInput_time (length_bits.comp (hbits.comp p)) (hh.comp p) (hG.comp p) (snd _ encRowBlock)

end GraphCounting.Wilf.Degrees.Reserve.Machine
