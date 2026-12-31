module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Logic.Function.Iterate

/-! # Ranking words by prefix counts

The count at a prefix gives the size of its interval in lexicographic
order. Each digit skips all the intervals belonging to smaller digits.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

def skip (count : List ℕ → ℕ) (w : List ℕ) (j : ℕ) :=
  ((List.range j).map fun i => count (w ++ [i])).sum

def rank (count : List ℕ → ℕ) (w : List ℕ) :=
  ((List.range w.length).map fun v => skip count (w.take v) (w.getD v 0)).sum

def advance (count : List ℕ → ℕ) (a : ℕ) (r : List ℕ × ℕ) :=
  let j := Nat.findGreatest (fun j => skip count r.1 j ≤ r.2) (a-1)
  (r.1 ++ [j], r.2 - skip count r.1 j)

def unrank (count : List ℕ → ℕ) (a m r : ℕ) :=
  ((advance count a)^[m] ([],r)).1

end GraphCounting.Wilf.Degrees.Reserve.Machine
