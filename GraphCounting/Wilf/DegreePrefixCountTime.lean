module

public import GraphCounting.Wilf.DegreePrefixCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Uniform polynomial bit cost of counting pattern completions -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n a k i m c o : X → ℕ}
    {h : X → Header} {u : X → List ℕ}

theorem piece_time (hu : ComputableInPolyTime u src (encList encUnary))
    (hm : ComputableInPolyTime m src encUnary) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => piece (u x) (m x) (i x)) src (encList encUnary) :=
  listTakeWithInput (listDropWithInput hu (unary_mul' hi hm)) hm

theorem legalBit_time (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => legalBit (u x)) src encBool :=
  decide_or (decide_eq' hu (const []))
    (decide_or (decide_eq' hu (const [0])) (decide_eq' hu (const [1])))

theorem legalParts_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hc : ComputableInPolyTime c src encUnary)
    (ho : ComputableInPolyTime o src encUnary)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => legalParts (columnLegal (a x)) (n x) (a x) (c x) (o x) (u x))
      src encBool := by
  have p := fst src encUnary
  have index := snd src encUnary
  have width := unary_add' ha (const 1)
  have start := unary_mul' hc width
  have suffix := listDropWithInput hu start
  have pad := listDropWithInput suffix ho
  have total := unary_add' (unary_mul' (const 2) (Binomial.length_time hn)) (const 1)
  have size := unary_sub' total (unary_add' start ho)
  refine bool_and' (bool_and' ?_ ?_) ?_
  · apply allWithInput (range.comp hc)
    exact columnLegal_time (ha.comp p) (piece_time (hu.comp p) (width.comp p) index)
  · apply allWithInput (range.comp ho)
    exact legalBit_time (piece_time (suffix.comp p) (const 1) index)
  · exact decide_eq' (listTakeWithInput (replicate size (const 0)) pad.length_list') pad

theorem packedProduct_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => packedProduct (n x) (a x) (h x) (u x)) src encNat := by
  have cols := columnKeys_time hn ha hh
  have outs := outsideKeys_time hn ha hh
  have suffix := listDropWithInput hu (unary_mul' cols.length_list' (unary_add' ha (const 1)))
  have base := packedBase_time hn
  exact binary_mul' (columnProduct_time hn ha hh cols base hu)
    (outsideProduct_time hn hh outs base suffix)

theorem countPrefix_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => countPrefix (n x) (a x) (k x) (h x) (u x)) src encNat := by
  have cols := columnKeys_time hn ha hh
  have outs := outsideKeys_time hn ha hh
  have good := legalParts_time hn ha cols.length_list' outs.length_list' hu
  exact good.ite (unpackCount_time hn hk (packedProduct_time hn ha hh hu)) (const 0)

end GraphCounting.Wilf.Degrees.Reserve.Machine
