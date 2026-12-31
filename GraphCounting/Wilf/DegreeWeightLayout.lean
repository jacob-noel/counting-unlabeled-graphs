module

public import GraphCounting.Wilf.DegreeReserveGuard

/-! # Finding the strips of §11.2 in an arbitrary permutation

The two sides are divided independently. A short final block supplies
columns but has no strip of its own. Each row list stores the original
labels, so the test for a later vertex only needs the header and one list.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Turing.MultiTapeTM

abbrev RowBlock := Bool × List ℕ
abbrev encRowBlock := encProd encBool (encList encUnary)

def pointLabels (n : ℕ) (h : Header) (s : Bool) : List ℕ :=
  (List.range n).filter fun i => decide (h.1.getD i 0 = i) && decide (h.2.getD i false = s)

def sideBlocks (n a : ℕ) (h : Header) (s : Bool) : List RowBlock :=
  let L := pointLabels n h s
  (List.range (L.length / a)).map fun j =>
    (s, (List.range a).map fun i => L.getD (a*j+i) 0)

def rowBlocks (n a : ℕ) (h : Header) : List RowBlock :=
  [false,true].flatMap (sideBlocks n a h)

def isColumn (h : Header) (b : RowBlock) (v : ℕ) : Bool :=
  let s := h.2.getD v false
  decide (h.1.getD v 0 = v) &&
    ((decide (b.1 = false) && s) ||
      (decide (b.1 = s) && b.2.all fun i => decide (i < v)))

noncomputable def rowBlock {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    (B : Block side a) : RowBlock :=
  (B.1, List.ofFn fun i => (vertex B i).val)

end GraphCounting.Wilf.Degrees.Reserve.Machine
