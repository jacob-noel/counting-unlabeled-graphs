import BoundedForm
import GraphCounting.Wilf.DegreeReflectionUniform
import MaskBoard

/-! # Decoding the leaf construction on Boolean adjacency matrices

Keep the nonleaves in their original order. Reading the submatrix and
the degree differences in that same order gives the graph and colors
required by the complement mask.
-/

namespace GraphCounting.Wilf.Degrees.Bounded.Machine

open GraphCounting.Wilf.Degrees.Reflection.Machine
open Turing.MultiTapeTM ComputableInPolyTime

private def retained (B : Board) : List ℕ :=
  (List.range B.length).filter fun v => decide (degree B.length B v ≠ 1)

private def submatrix (n : ℕ) (B : Board) : Board :=
  make n fun i j => read B ((retained B).getD i 0) ((retained B).getD j 0)

private def recoveredColors (n : ℕ) (B : Board) : List Bool :=
  (List.range n).map fun i =>
    decide (degree B.length B ((retained B).getD i 0) - degree n (submatrix n B) i = 3)

def unleaf (n : ℕ) (B : Board) : Board :=
  masked n (recoveredColors n B) (submatrix n B)

section Correctness

open scoped Classical
variable {m n : ℕ} (C : SimpleGraph (Fin m))

/-- Filtering the range gives the same order as the finset enumeration. -/
private theorem retained_eq :
    retained (board C) = (nonleaves C).sort.map Fin.val := by
  have len : (board C).length = m := List.length_ofFn
  rw [retained,len,← List.map_coe_finRange_eq_range,List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.SortedLT.eq_of_mem_iff
    (((List.sortedLT_finRange m).pairwise.filter _).sortedLT) (Finset.sortedLT_sort _)
  intro v
  simp [nonleaves,degree_eq]

variable (h : (nonleaves C).card = n)
include h

private theorem retained_at (i : Fin n) :
    (retained (board C)).getD i.val 0 = ((nonleaves C).orderEmbOfFin h i).val := by
  rw [retained_eq,List.getD_eq_getElem _ _ (by simp [h]),List.getElem_map,
    Finset.orderEmbOfFin_apply,Fin.getElem_fin]

private theorem submatrix_eq : submatrix n (board C) = board (stripped C h) := by
  apply make_eq
  intro i j
  rw [retained_at C h i,retained_at C h j,read_board]
  exact decide_eq_decide.mpr Iff.rfl

private theorem recoveredColors_eq :
    recoveredColors n (board C) = List.ofFn (readPaint C h) := by
  apply range_map
  intro i
  have len : (board C).length = m := List.length_ofFn
  rw [len,retained_at C h i,submatrix_eq C h,degree_eq,degree_eq,readPaint]

theorem unleaf_board : unleaf n (board C) = board (decode n C) := by
  rw [unleaf,recoveredColors_eq C h,submatrix_eq C h,masked_board,decode,dite_eq_left h]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {B : X → Board}

private theorem retained_time (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => retained (B x)) src (encList encUnary) := by
  apply filterWithInput (range.comp hB.length_list')
  have p := fst src encUnary
  exact decide_ne (degree_time (hB.length_list'.comp p) (hB.comp p) (snd src encUnary)) (const 1)

private theorem submatrix_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => submatrix (n x) (B x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have labels := (retained_time hB).comp p.fst'
  exact read_time (hB.comp p.fst') (listGetDWithInput labels p.snd' 0)
    (listGetDWithInput labels (snd _ encUnary) 0)

private theorem recoveredColors_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => recoveredColors (n x) (B x)) src (encList encBool) := by
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  have i := snd src encUnary
  have old := listGetDWithInput ((retained_time hB).comp p) i 0
  have before := degree_time (hB.length_list'.comp p) (hB.comp p) old
  have after := degree_time (hn.comp p) ((submatrix_time hn hB).comp p) i
  exact decide_eq' (unary_sub' before after) (const 3)

theorem unleaf_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => unleaf (n x) (B x)) src encBoard :=
  masked_time hn (recoveredColors_time hn hB) (submatrix_time hn hB)

end Time
end GraphCounting.Wilf.Degrees.Bounded.Machine
