module

public import GraphCounting.Wilf.DegreeScanPaint
public import GraphCounting.Wilf.DegreeScanTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Bit cost of rewriting the later stars

For each pair, search for its block and column in the scan. The
default index of a missing entry is the length of the list.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n s a d u v : X → ℕ} {G : X → Board}
  {xs : X → List (ℕ × ℕ)} {w : X → List ℕ}

private theorem entry_time (ha : ComputableInPolyTime a src encUnary)
    (hx : ComputableInPolyTime xs src (encList (encProd encUnary encUnary)))
    (hG : ComputableInPolyTime G src encBoard)
    (hw : ComputableInPolyTime w src (encList encUnary))
    (hu : ComputableInPolyTime u src encUnary) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => paintEntry (a x) (xs x) (G x) (w x) (u x) (v x))
      src encBool := by
  have index := idxOfWithInput hx ((unary_div' hu ha).prod hv)
  exact ite_decide (unary_lt' index hx.length_list')
    (decide_eq' (unary_mod' hu ha) (listGetDWithInput hw index 0)) (read_time hG hu hv)

theorem paint_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (ha : ComputableInPolyTime a src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hG : ComputableInPolyTime G src encBoard)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => paint (n x) (s x) (a x) (d x) (G x) (w x))
      src encBoard := by
  have list := scan_time hn hs ha hd hG
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  exact entry_time (ha.comp p.fst') (list.comp p.fst') (hG.comp p.fst') (hw.comp p.fst')
    (unary_min' i j) (unary_max' i j)

end GraphCounting.Wilf.Degrees.Reserve.Machine
