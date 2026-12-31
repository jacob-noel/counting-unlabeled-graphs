module

public import GraphCounting.Wilf.DegreeWeightLayout
public import GraphCounting.Wilf.DegreePositionMass

/-! # The integer pattern calculation in §11.2

A matrix supplies one realization. In each strip we subtract the marks
of its singleton columns before applying the row recurrence. The value
therefore works for any realization. For the position code we separately
require every singleton to use row zero.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Cost Reflection.Machine

def columnMarks (G : Board) (B : RowBlock) (v : ℕ) : List ℕ :=
  (List.range B.2.length).filter fun i =>
    !(decide (Reflection.Machine.read G (B.2.getD i 0) v = B.1))

def starColumns (n : ℕ) (h : Header) (G : Board) (B : RowBlock) : List ℕ :=
  (List.range n).filter fun v =>
    isColumn h B v && decide ((columnMarks G B v).length = 1)

def firstRows (n : ℕ) (h : Header) (G : Board) (blocks : List RowBlock) : Bool :=
  blocks.all fun B =>
    (starColumns n h G B).all fun v => decide (columnMarks G B v = [0])

def stripRows (n : ℕ) (G : Board) (B : RowBlock) (stars : List ℕ) : List Row :=
  (List.range B.2.length).map fun i =>
    let d := Reflection.Machine.degree n G (B.2.getD i 0)
    let usedHere := (stars.filter fun v => decide (columnMarks G B v = [i])).length
    (B.1,charge n B.1 d - usedHere)

def stripInput (n : ℕ) (h : Header) (G : Board) (B : RowBlock) : StripData :=
  let stars := starColumns n h G B
  (stars,stripRows n G B stars)

/-- Every vertex outside the rows has a fixed degree. Testing all
vertices of a nontrivial cycle repeats the same Boolean test. -/
def otherPass (bits : List Bool) (h : Header) (G : Board) (blocks : List RowBlock) : Bool :=
  (List.range bits.length).all fun v =>
    (blocks.any fun B => B.2.any fun i => decide (i = v)) ||
      let d := Reflection.Machine.degree bits.length G v
      bits.getD d false && decide (high bits.length d = h.2.getD v false)

def patternValue (bits : List Bool) (h : Header) (G : Board) (blocks : List RowBlock) : ℕ :=
  count bits (blocks.map (stripInput bits.length h G)) [] *
    (if otherPass bits h G blocks then 1 else 0)

end GraphCounting.Wilf.Degrees.Reserve.Machine
