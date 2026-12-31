module

public import GraphCounting.Wilf.DegreeWeightedOrbitCycles
public import GraphCounting.Wilf.DegreeGridPrefix
public import GraphCounting.Wilf.InsertionSubstitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum

/-! # The cost offset in (11.3)

The first labels used to read the grid also identify the members of
each cycle. Count those members and charge the high side once per
cycle, before reading any determinant row.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def gridLength (n : ℕ) (h : Header) (i : ℕ) : ℕ :=
  ((List.range n).map fun j => if gridFirst n h j = gridFirst n h i then 1 else 0).sum

def gridOffset (n : ℕ) (h : Header) : ℕ :=
  cycleTotal n h fun i => Cost.base n (gridLength n h i) (h.2.getD i false)

section Correctness

variable {n : ℕ} (b : Table.Sides n)

theorem gridLength_eq (i : Fin n) :
    gridLength n (header b) i.val = cycleLen (classOf (Table.rep b.1) i) := by
  have inj : Function.Injective (@firstVertex n (Table.rep b.1)) :=
    Function.LeftInverse.injective firstVertex_class
  rw [gridLength,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
  simp only [gridFirst_eq,Fin.val_inj,inj.eq_iff,Finset.sum_boole,Nat.cast_id]
  rfl

theorem gridOffset_eq : gridOffset n (header b) = Cost.totalBase b.2 := by
  apply cycleTotal_eq b _ (fun c => Cost.base n (cycleLen c) (b.2 c))
  intro i
  rw [gridLength_eq,header_side]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n i : X → ℕ} {h : X → Header}
    (hn : ComputableInPolyTime n src encUnary) (hh : ComputableInPolyTime h src encHeader)

include hn hh

theorem gridLength_time (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => gridLength (n x) (h x) (i x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have x := fst src encUnary
  have first := gridFirst_time (hn.comp x) (hh.comp x) (snd src encUnary)
  exact ite_decide (decide_eq' first ((gridFirst_time hn hh hi).comp x)) (const 1) (const 0)

theorem gridOffset_time :
    ComputableInPolyTime (fun x => gridOffset (n x) (h x)) src encUnary := by
  apply cycleTotal_time hn hh
  have x := fst src encUnary
  have i := snd src encUnary
  have high := listGetDWithInput (bitsToList.comp (hh.snd'.comp x)) i false
  have len := gridLength_time (hn.comp x) (hh.comp x) i
  exact high.ite (unary_mul' len (unary_sub' (hn.comp x) (const 1))) (const 0)

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
