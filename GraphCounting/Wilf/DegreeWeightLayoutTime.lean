module

public import GraphCounting.Wilf.DegreeWeightLayout
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Reading both sides of the strip layout in polynomial bit time -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n a v : X → ℕ} {h : X → Header}
    {s : X → Bool} {b : X → RowBlock}

theorem pointLabels_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hs : ComputableInPolyTime s src encBool) :
    ComputableInPolyTime (fun x => pointLabels (n x) (h x) (s x)) src (encList encUnary) := by
  apply filterWithInput (range.comp hn)
  have p := fst src encUnary
  have i := snd src encUnary
  exact bool_and' (decide_eq' (listGetDWithInput (hh.fst'.comp p) i 0) i)
    (decide_eq' (listGetDWithInput ((bitsToList.comp hh.snd').comp p) i false) (hs.comp p))

theorem sideBlocks_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hs : ComputableInPolyTime s src encBool) :
    ComputableInPolyTime (fun x => sideBlocks (n x) (a x) (h x) (s x))
      src (encList encRowBlock) := by
  have labels := pointLabels_time hn hh hs
  apply mapWithInput (range.comp (unary_div' labels.length_list' ha))
  have p := fst src encUnary
  refine (hs.comp p).prod ?_
  apply mapWithInput (range.comp (ha.comp p))
  have q := fst (encProd src encUnary) encUnary
  have start := unary_mul' (ha.comp q.fst') q.snd'
  exact listGetDWithInput (labels.comp q.fst') (unary_add' start (snd _ encUnary)) 0

theorem rowBlocks_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader) :
    ComputableInPolyTime (fun x => rowBlocks (n x) (a x) (h x)) src (encList encRowBlock) := by
  apply flatMapWithInput (encA := encBool) (const [false,true])
  have p := fst src encBool
  exact sideBlocks_time (hn.comp p) (ha.comp p) (hh.comp p) (snd src encBool)

theorem isColumn_time (hh : ComputableInPolyTime h src encHeader)
    (hb : ComputableInPolyTime b src encRowBlock) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => isColumn (h x) (b x) (v x)) src encBool := by
  have side := listGetDWithInput (bitsToList.comp hh.snd') hv false
  refine bool_and' (decide_eq' (listGetDWithInput hh.fst' hv 0) hv) ?_
  refine bool_or' (bool_and' (decide_eq' hb.fst' (const false)) side)
    (bool_and' (decide_eq' hb.fst' side) ?_)
  apply allWithInput hb.snd'
  exact unary_lt' (snd src encUnary) (hv.comp (fst src encUnary))

end GraphCounting.Wilf.Degrees.Reserve.Machine
