module

public import GraphCounting.Wilf.DegreeScan
public import GraphCounting.Wilf.DegreeStripData

/-! # The strip data read from an adjacency matrix

Each star contributes a digit giving the unique marked row. In a
fixed block subtract these marks from each row degree to recover its
base count. All the blocks used here are on the low side.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine

def positions (xs : List (ℕ × ℕ)) (j : ℕ) :=
  (List.range xs.length).filter fun i => decide ((xs.getD i (0,0)).1 = j)

def scanWord (n s a d : ℕ) (G : Board) :=
  (scan n s a d G).map fun t => (marked a G t.1 t.2).getD 0 0

def scanStrip (n s a d : ℕ) (G : Board) (j : ℕ) : StripData :=
  let js := positions (scan n s a d G) j
  (js, (List.range a).map fun i =>
    (false, Reflection.Machine.degree n G (a*j+i) - used js (scanWord n s a d G) i))

def scanData (n s a d : ℕ) (G : Board) :=
  (Layout.Params.blockNumbers n s a d).map (scanStrip n s a d G)

open scoped Classical in
theorem degree_eq {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    Reflection.Machine.degree n (board G) i.val = G.degree i := by
  have e := digits_eq G
  unfold digits at e
  have hi : i.val < ((List.range n).map (degree n (board G))).length := by simp
  have hj : i.val < (List.ofFn (Reflection.degrees G)).length := by simp
  have at_i := congrArg (fun l : List ℕ => l.getD i.val 0) e
  simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
    List.getElem_map,List.getElem_range,List.getElem_ofFn,Reflection.degrees] using at_i

end GraphCounting.Wilf.Degrees.Reserve.Machine
