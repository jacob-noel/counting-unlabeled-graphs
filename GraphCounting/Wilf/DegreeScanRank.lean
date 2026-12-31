module

public import GraphCounting.Wilf.DegreeScanTime

/-! # Counts and ranks for the assignments read from a board

The empty prefix gives the total number of assignments. The same
completion counts rank the observed word and recover the word at a
specified rank, using the number of stars as its length.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

def boardCount (bits : List Bool) (n s a d : ℕ) (G : Board) :=
  count bits (scanData n s a d G) []

def boardRank (bits : List Bool) (n s a d : ℕ) (G : Board) :=
  rank (count bits (scanData n s a d G)) (scanWord n s a d G)

def boardUnrank (bits : List Bool) (n s a d : ℕ) (G : Board) (r : ℕ) :=
  unrank (count bits (scanData n s a d G)) a (scan n s a d G).length r

variable {X : Type} {src : X ↪ List Bool} {bits : X → List Bool}
  {n s a d r : X → ℕ} {G : X → Board}

theorem boardCount_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => boardCount (bits x) (n x) (s x) (a x) (d x) (G x))
      src encNat :=
  count_time hb (scanData_time hn hs ha hd hG) (const [])

theorem boardRank_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => boardRank (bits x) (n x) (s x) (a x) (d x) (G x))
      src encNat :=
  stripRank_time hb (scanData_time hn hs ha hd hG) (scanWord_time hn hs ha hd hG)

theorem boardUnrank_time (hb : ComputableInPolyTime bits src encBits)
    (hn : ComputableInPolyTime n src encUnary) (hs : ComputableInPolyTime s src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hG : ComputableInPolyTime G src encBoard) (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun x => boardUnrank (bits x) (n x) (s x) (a x) (d x) (G x) (r x))
      src (encList encUnary) :=
  stripUnrank_time hb (scanData_time hn hs ha hd hG) ha (scan_time hn hs ha hd hG).length_list' hr

end GraphCounting.Wilf.Degrees.Reserve.Machine
