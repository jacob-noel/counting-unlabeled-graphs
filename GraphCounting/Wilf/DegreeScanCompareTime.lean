module

public import GraphCounting.Wilf.DegreeScanCompare
public import GraphCounting.Wilf.DegreeScanPaintTime

/-! # Time to compare the patterns of two boards -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n a d : X → ℕ} {G H : X → Board}

theorem resetStars_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => resetStars (n x) (a x) (d x) (G x)) src encBoard := by
  apply paint_time hn (const 0) ha hd hG
  exact mapWithInput (scan_time hn (const 0) ha hd hG) (const 0)

theorem samePattern_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) (hH : ComputableInPolyTime H src encBoard) :
    ComputableInPolyTime (fun x => samePattern (n x) (a x) (d x) (G x) (H x)) src encBool :=
  decide_eq' (resetStars_time hn ha hd hG) (resetStars_time hn ha hd hH)

end GraphCounting.Wilf.Degrees.Reserve.Machine
