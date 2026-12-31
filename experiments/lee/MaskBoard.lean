import GraphCounting.Wilf.DegreeReflectionUniform
import BoundedForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # The complement mask on Boolean adjacency matrices

The encoder computes colors from degrees. The decoder reads them from
the deleted leaves. Both use the same transformation of the matrix,
including the same tie rule for the smaller color class.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open Turing.MultiTapeTM ComputableInPolyTime
open GraphCounting.Wilf.Degrees.Reflection.Machine
open GraphCounting.Wilf.Insertion.Cost (high)

def color (n : ℕ) (B : Board) (i : ℕ) : Bool := high n (degree n B i)

private def countSide (n : ℕ) (colors : List Bool) (b : Bool) :=
  ((List.range n).map fun i => if colors.getD i false = b then 1 else 0).sum

private def flipEntry (n : ℕ) (colors : List Bool) (i j : ℕ) : Bool :=
  if colors.getD i false = colors.getD j false then colors.getD i false
  else decide (countSide n colors true ≤ countSide n colors false)

def masked (n : ℕ) (colors : List Bool) (B : Board) : Board :=
  make n fun i j =>
    if flipEntry n colors i j then decide (i ≠ j) && !(read B i j)
    else read B i j

section Correctness

open scoped Classical
variable {n : ℕ}

theorem degree_eq (G : SimpleGraph (Fin n)) (i : Fin n) :
    degree n (board G) i.val = G.degree i := by
  have e := digits_eq G
  unfold digits at e
  have hi : i.val < ((List.range n).map (degree n (board G))).length := by simp
  have hj : i.val < (List.ofFn (Reflection.degrees G)).length := by simp
  have at_i := congrArg (fun l : List ℕ => l.getD i.val 0) e
  simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
    List.getElem_map,List.getElem_range,List.getElem_ofFn,Reflection.degrees] using at_i

theorem color_eq (G : SimpleGraph (Fin n)) (i : Fin n) :
    color n (board G) i.val = paint G i := by
  rw [color,degree_eq,paint]

private theorem get_color (c : Fin n → Bool) (i : Fin n) :
    (List.ofFn c).getD i.val false = c i := by
  rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]

private theorem countSide_eq (c : Fin n → Bool) (b : Bool) :
    countSide n (List.ofFn c) b = (part c b).card := by
  unfold countSide
  rw [range_map (g := fun i : Fin n => if c i = b then 1 else 0)
    (fun i => by rw [get_color]),List.sum_ofFn,Finset.sum_boole,Nat.cast_id]
  rfl

private theorem flipEntry_eq (c : Fin n → Bool) (i j : Fin n) :
    flipEntry n (List.ofFn c) i.val j.val = flipPair c i j := by
  rw [flipEntry,get_color,get_color,countSide_eq,countSide_eq,flipPair,smaller]

theorem masked_board (G : SimpleGraph (Fin n)) (c : Fin n → Bool) :
    masked n (List.ofFn c) (board G) = board (transform c G) := by
  unfold masked
  apply make_eq
  intro i j
  rw [flipEntry_eq,read_board]
  cases h : flipPair c i j <;>
    simp [transform,h,SimpleGraph.compl_adj,Fin.val_inj]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n i j : X → ℕ}
  {B : X → Board} {colors : X → List Bool}

theorem degree_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => degree (n x) (B x) (i x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  exact (read_time (hB.comp p) (hi.comp p) (snd _ encUnary)).ite (const 1) (const 0)

theorem color_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => color (n x) (B x) (i x)) src encBool :=
  unary_lt' (unary_div' (unary_sub' hn (const 1)) (const 2)) (degree_time hn hB hi)

private theorem countSide_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime colors src (encList encBool)) (b : Bool) :
    ComputableInPolyTime (fun x => countSide (n x) (colors x) b) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have side := listGetDWithInput (hc.comp (fst src encUnary)) (snd src encUnary) false
  exact ite_decide (decide_eq' side (const b)) (const 1) (const 0)

private theorem flipEntry_time (hn : ComputableInPolyTime n src encUnary)
    (hc : ComputableInPolyTime colors src (encList encBool))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => flipEntry (n x) (colors x) (i x) (j x)) src encBool := by
  have left := listGetDWithInput hc hi false
  have right := listGetDWithInput hc hj false
  exact ite_decide (decide_eq' left right) left
    (unary_le.comp ((countSide_time hn hc true).prod (countSide_time hn hc false)))

theorem masked_time (hn : ComputableInPolyTime n src encUnary)
    (hcolors : ComputableInPolyTime colors src (encList encBool))
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => masked (n x) (colors x) (B x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  have bit := read_time (hB.comp p.fst') i j
  have flip := flipEntry_time (hn.comp p.fst') (hcolors.comp p.fst') i j
  exact flip.ite (bool_and' (decide_ne i j) (bool_not.comp bit)) bit

end Time
end GraphCounting.Wilf.Degrees.Bounded.Machine

#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.degree_eq
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.color_eq
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.masked_board
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.color_time
#print axioms GraphCounting.Wilf.Degrees.Bounded.Machine.masked_time
