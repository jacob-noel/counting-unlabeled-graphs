module

public import GraphCounting.Wilf.DegreeStripData
public import GraphCounting.Wilf.DegreeLexTime
import GraphCounting.Wilf.DegreeRowTableTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! # Ranking assignments to the strips in polynomial bit time

A prefix fixes some of the star positions. For each row we test all
possible additional marks, then apply the integer recurrence on that
table. The product over the strips is the binary prefix count used by
both ranking algorithms.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Insertion.Cost Turing.MultiTapeTM ComputableInPolyTime

abbrev encStrip := encProd (encList encUnary) (encList (encProd encBool encUnary))
abbrev encStrips := encList encStrip

variable {X : Type} {src : X ↪ List Bool} {bits : X → List Bool} {js w : X → List ℕ}
  {i a m r : X → ℕ} {row : X → Row} {s : X → StripData} {strips : X → List StripData}

private theorem free_time (hj : ComputableInPolyTime js src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => free (js x) (w x)) src encUnary := by
  apply length_list'
  apply filterWithInput hj
  exact unary_le' (hw.length_list'.comp (fst src encUnary)) (snd src encUnary)

private theorem used_time (hj : ComputableInPolyTime js src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary))
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => used (js x) (w x) (i x)) src encUnary := by
  apply length_list'
  apply filterWithInput hj
  have p := fst src encUnary
  have j := snd src encUnary
  have word := hw.comp p
  exact bool_and' (unary_lt' j word.length_list')
    (decide_eq' (listGetDWithInput word j 0) (hi.comp p))

private theorem allowed_time (hb : ComputableInPolyTime bits src encBits)
    (hr : ComputableInPolyTime row src (encProd encBool encUnary))
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => allowed (bits x) (row x) (i x)) src encBool := by
  have mask := bitsToList.comp hb
  have last := unary_sub' mask.length_list' (const 1)
  have marks := unary_add' hr.snd' hi
  have d := hr.fst'.ite (unary_sub' last marks) marks
  have side := unary_lt' (unary_div' last (const 2)) d
  exact bool_and' (listGetDWithInput mask d false) (decide_eq' side hr.fst')

private theorem tests_time (hb : ComputableInPolyTime bits src encBits)
    (hs : ComputableInPolyTime s src encStrip)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => tests (bits x) (s x) (w x)) src
      (encList (encList encBool)) := by
  apply mapWithInput (range.comp hs.snd'.length_list')
  have p := fst src encUnary
  have index := snd src encUnary
  have base := used_time (hs.fst'.comp p) (hw.comp p) index
  have data := listGetDWithInput (hs.snd'.comp p) index (false,0)
  have width := unary_add' (free_time hs.fst' hw) (const 1)
  apply mapWithInput (range.comp (width.comp p))
  have q := fst (encProd src encUnary) encUnary
  exact allowed_time (hb.comp q.fst') (data.comp q)
    (unary_add' (base.comp q) (snd _ encUnary))

theorem count_time (hb : ComputableInPolyTime bits src encBits)
    (hs : ComputableInPolyTime strips src encStrips)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => count (bits x) (strips x) (w x)) src encNat := by
  apply binary_prod.comp
  apply mapWithInput hs
  have p := fst src encStrip
  have strip := snd src encStrip
  exact DP.count_time (free_time strip.fst' (hw.comp p))
    (tests_time (hb.comp p) strip (hw.comp p))

theorem stripRank_time (hb : ComputableInPolyTime bits src encBits)
    (hs : ComputableInPolyTime strips src encStrips)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => rank (count (bits x) (strips x)) (w x)) src encNat := by
  have p := fst src (encList encUnary)
  exact rank_time (count := fun x => count (bits x) (strips x))
    (count_time (hb.comp p) (hs.comp p) (snd _ (encList encUnary))) hw

theorem stripUnrank_time (hb : ComputableInPolyTime bits src encBits)
    (hs : ComputableInPolyTime strips src encStrips)
    (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime m src encUnary)
    (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => unrank (count (bits x) (strips x)) (a x) (m x) (r x))
      src (encList encUnary) := by
  have p := fst src (encList encUnary)
  exact unrank_time (count := fun x => count (bits x) (strips x))
    (count_time (hb.comp p) (hs.comp p) (snd _ (encList encUnary))) ha hm hr

end GraphCounting.Wilf.Degrees.Reserve.Machine
