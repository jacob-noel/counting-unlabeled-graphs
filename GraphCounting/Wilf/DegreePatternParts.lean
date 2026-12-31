module

public import GraphCounting.Wilf.DegreePatternCounts
public import GraphCounting.Wilf.DegreeColumnCount
public import GraphCounting.Wilf.DegreeInputBlocks

/-! # Testing a proposed numeric prefix block by block

We split after the last column and again after the last outside bit.
The remaining letters are prescribed padding. The two tests on the
variable parts are independent, before the cost bound is imposed.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip
open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (P : Pattern b.2 a)

theorem columnDigits_length (s : Symbol a) : (columnDigits s).length = a+1 := by
  rw [columnDigits,List.length_map,List.length_ofFn]

private theorem nd_order {ι : Type} [Fintype ι] {key : ι → ℕ}
    (inj : Function.Injective key) : (inKeyOrder inj).Nodup := by
  let _ := LinearOrder.lift' _ inj
  exact sort_nodup _ _

def padLength (n a cols outs : ℕ) := 2*n.choose 2+1 - (cols*(a+1)+outs)

private theorem word_parts :
    let C := orderedColumns b.2 ha
    let O := orderedOutside b.2 a
    numericWord b ha P =
      C.flatMap (fun c => columnDigits (P.1 c.1 c.2)) ++
      (O.flatMap (fun o => [if P.2 o then 1 else 0]) ++
        List.replicate (padLength n a C.length O.length) 0) := by
  intro C O
  have size : (slotList b.2 ha).length = C.length*(a+1)+O.length := by
    simp only [slotList,List.length_append,List.length_flatMap,List.length_ofFn,
      List.map_const',List.sum_replicate,smul_eq_mul,List.length_map,C,O]
  have bits (L : List (Outside b.2 a)) :
      L.flatMap (fun o => [if P.2 o then 1 else 0]) =
        L.map fun o => if P.2 o then 1 else 0 := by
    induction L <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,
      List.map_cons,List.cons_append,List.nil_append]
  simp only [numericWord,patternWord,List.map_append,List.map_replicate,
    List.length_map,size,padLength,bits]
  rw [slotList,List.map_append,List.map_append,List.append_assoc]
  apply congrArg₂ (· ++ ·)
  · rw [List.map_flatMap,List.map_flatMap]
    apply congrArg C.flatMap
    funext c
    rw [List.map_ofFn]
    rfl
  · simp only [List.map_map,Function.comp_def,Insertion.Strip.read,Sum.elim_inr,letterCode]
    simp [O]

theorem word_parts_iff (u : List ℕ) :
    let C := orderedColumns b.2 ha
    let O := orderedOutside b.2 a
    let v := u.drop (C.length * (a+1))
    agreesUpTo (numericWord b ha P) u ↔
      (∀ c : AllColumns b.2 a, agreesUpTo (columnDigits (P.1 c.1 c.2))
        (piece u (a+1) (C.idxOf c))) ∧
      (∀ o : Outside b.2 a, agreesUpTo [if P.2 o then 1 else 0] (piece v 1 (O.idxOf o))) ∧
        agreesUpTo (List.replicate (padLength n a C.length O.length) 0) (v.drop O.length) := by
  dsimp only
  have nc : (orderedColumns b.2 ha).Nodup := nd_order _
  have no : (orderedOutside b.2 a).Nodup := nd_order _
  rw [word_parts b ha P,
    agrees_blocks _ nc (fun c => columnDigits (P.1 c.1 c.2)) (fun _ => columnDigits_length _) _ _,
    agrees_blocks _ no (fun o => [if P.2 o then 1 else 0]) (m := 1) (fun _ => rfl) _ _]
  simp only [orderedColumns,orderedOutside,mem_inKeyOrder,forall_const,mul_one]

end GraphCounting.Wilf.Degrees.Reserve.Machine
