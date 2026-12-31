module

public import GraphCounting.Wilf.DegreeScanBlocks
public import GraphCounting.Wilf.DegreeLexWords
public import GraphCounting.Wilf.DegreeReflectionMachine

/-! # Reading the later stars in block and column order -/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine

def marked (a : ℕ) (G : Board) (j v : ℕ) : List ℕ :=
  (List.range a).filter fun i => Reflection.Machine.read G (a*j+i) v

def scan (n s a d : ℕ) (G : Board) : List (ℕ × ℕ) :=
  (Layout.Params.blockNumbers n s a d).flatMap fun j =>
    ((List.range n).filter fun v =>
      decide (a*(j+1) ≤ v) && decide ((marked a G j v).length = 1)).map fun v => (j,v)

def tag {n a : ℕ} {side : Cycles (1 : Equiv.Perm (Fin n)) → Bool}
    {P : Pattern side a} {I : Finset (Block side a)} (u : Slot P I) : ℕ × ℕ :=
  (u.1.val.2.val,u.2.val.val.val)

end GraphCounting.Wilf.Degrees.Reserve.Machine
