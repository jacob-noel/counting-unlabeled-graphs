module

public import GraphCounting.Wilf.DegreeScanData
public import GraphCounting.Wilf.DegreeStripDataTime
public import GraphCounting.Wilf.DegreeLayoutTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Computing the strip data in polynomial bit time

The scan runs over the full low blocks. For each later vertex it
counts the marked rows, retaining the position if exactly one row
is marked. The word and the block data use this common ordering.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n s a d i j v : X → ℕ}
  {G : X → Board}

theorem degree_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime G src encBoard) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => degree (n x) (G x) (i x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  exact (read_time (hB.comp p) (hi.comp p) (snd _ encUnary)).ite (const 1) (const 0)

theorem blockNumbers_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => Layout.Params.blockNumbers (n x) (s x) (a x) (d x)) src
      (encList encUnary) := by
  have low := unary_sub' hn (Layout.Machine.delta_time hn hd)
  apply filterWithInput (range.comp (unary_div' low ha))
  exact unary_le' ((unary_div' hs ha).comp (fst src encUnary)) (snd src encUnary)

theorem marked_time (ha : ComputableInPolyTime a src encUnary)
    (hG : ComputableInPolyTime G src encBoard)
    (hj : ComputableInPolyTime j src encUnary) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => marked (a x) (G x) (j x) (v x)) src
      (encList encUnary) := by
  apply filterWithInput (range.comp ha)
  have p := fst src encUnary
  have row := unary_add' ((unary_mul' ha hj).comp p) (snd src encUnary)
  exact read_time (hG.comp p) row (hv.comp p)

theorem scan_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => scan (n x) (s x) (a x) (d x) (G x)) src
      (encList (encProd encUnary encUnary)) := by
  apply flatMapWithInput (blockNumbers_time hn hs ha hd)
  have p := fst (encProd src encUnary) encUnary
  have col := snd (encProd src encUnary) encUnary
  refine mapWithInput ?_ (p.snd'.prod col)
  apply filterWithInput (range.comp (hn.comp (fst src encUnary)))
  have first := unary_mul' (ha.comp p.fst') (unary_add' p.snd' (const 1))
  have marks := marked_time (ha.comp p.fst') (hG.comp p.fst') p.snd' col
  exact bool_and' (unary_le' first col) (decide_eq' marks.length_list' (const 1))

theorem scanWord_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => scanWord (n x) (s x) (a x) (d x) (G x)) src
      (encList encUnary) := by
  apply mapWithInput (scan_time hn hs ha hd hG)
  have p := fst src (encProd encUnary encUnary)
  have slot := snd src (encProd encUnary encUnary)
  exact listGetDWithInput (marked_time (ha.comp p) (hG.comp p) slot.fst' slot.snd') (const 0) 0

private theorem positions_time {xs : X → List (ℕ × ℕ)}
    (hx : ComputableInPolyTime xs src (encList (encProd encUnary encUnary)))
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => positions (xs x) (j x)) src (encList encUnary) := by
  apply filterWithInput (range.comp hx.length_list')
  have p := fst src encUnary
  have slot := listGetDWithInput (hx.comp p) (snd src encUnary) (0,0)
  exact decide_eq' slot.fst' (hj.comp p)

private theorem scanStrip_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hG : ComputableInPolyTime G src encBoard)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => scanStrip (n x) (s x) (a x) (d x) (G x) (j x))
      src encStrip := by
  have js := positions_time (scan_time hn hs ha hd hG) hj
  have word := scanWord_time hn hs ha hd hG
  refine js.prod ?_
  apply mapWithInput (range.comp ha)
  have p := fst src encUnary
  have row := snd src encUnary
  have label := unary_add' ((unary_mul' ha hj).comp p) row
  have total := degree_time (hn.comp p) (hG.comp p) label
  refine (const false).prod (unary_sub' total ?_)
  apply length_list'
  apply filterWithInput (js.comp p)
  have q := fst (encProd src encUnary) encUnary
  have index := snd (encProd src encUnary) encUnary
  have digits := word.comp q.fst'
  exact bool_and' (unary_lt' index digits.length_list')
    (decide_eq' (listGetDWithInput digits index 0) q.snd')

theorem scanData_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => scanData (n x) (s x) (a x) (d x) (G x))
      src encStrips := by
  apply mapWithInput (blockNumbers_time hn hs ha hd)
  have p := fst src encUnary
  exact scanStrip_time (hn.comp p) (hs.comp p) (ha.comp p) (hd.comp p) (hG.comp p)
    (snd src encUnary)

end GraphCounting.Wilf.Degrees.Reserve.Machine
