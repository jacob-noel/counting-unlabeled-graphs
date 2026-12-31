module

public import GraphCounting.Wilf.DegreeRowTable
public import GraphCounting.Wilf.DegreeLexWords
public import GraphCounting.Wilf.DegreeNormalize

/-! # Counting completions from strip data

The entries for one block are its star positions in the ordered word
and the sign and base mark count of each row. A position before the
end of the prefix adds a mark to its prescribed row. The other
positions are the columns still available to the recurrence.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Insertion.Cost

abbrev Row := Bool × ℕ
abbrev StripData := List ℕ × List Row

def free (js w : List ℕ) :=
  (js.filter fun j => decide (w.length ≤ j)).length

def used (js w : List ℕ) (i : ℕ) :=
  (js.filter fun j => decide (j < w.length) && decide (w.getD j 0 = i)).length

def allowed (bits : List Bool) (r : Row) (u : ℕ) :=
  let d := charge bits.length r.1 (r.2 + u)
  bits.getD d false && decide (high bits.length d = r.1)

def tests (bits : List Bool) (s : StripData) (w : List ℕ) :=
  (List.range s.2.length).map fun i =>
    let base := used s.1 w i
    (List.range (free s.1 w + 1)).map fun j => allowed bits (s.2.getD i (false,0)) (base+j)

def completions (bits : List Bool) (s : StripData) (w : List ℕ) :=
  DP.count (free s.1 w) (tests bits s w)

def count (bits : List Bool) (strips : List StripData) (w : List ℕ) :=
  (strips.map fun s => completions bits s w).prod

theorem bit_iff (bits : List Bool) (d : ℕ) :
    bits.getD d false = true ↔ d ∈ allowedSet bits := by
  by_cases h : d < bits.length
  · simp [allowedSet,h]
  · simp [allowedSet,h,List.getD_eq_getElem?_getD]

theorem allowed_iff (bits : List Bool) (r : Row) (u : ℕ) :
    allowed bits r u = true ↔
      charge bits.length r.1 (r.2 + u) ∈ sideSet bits.length (allowedSet bits) r.1 := by
  simp only [allowed,Bool.and_eq_true,bit_iff,decide_eq_true_eq,sideSet,Finset.mem_filter]

theorem tests_get (bits : List Bool) (s : StripData) (w : List ℕ) {i j : ℕ}
    (hi : i < s.2.length) (hj : j ≤ free s.1 w) :
    ((tests bits s w).getD i []).getD j false =
      allowed bits (s.2.getD i (false,0)) (used s.1 w i + j) := by
  simp [tests,List.getD_eq_getElem?_getD,hi,Nat.lt_succ_of_le hj]

end GraphCounting.Wilf.Degrees.Reserve.Machine
