module

public import GraphCounting.Wilf.DegreeHeadPrefix
public import GraphCounting.Wilf.DegreeTakeBlocks

/-! # A cut of the pattern tree

Cut the actual word after d letters. Each column receives the part of
the prefix left after the preceding columns. An outside orbit receives
its bit exactly when the cut reaches it. The resulting test is shared
by the integer count and the weighted sum.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
  (ha : 0 < a) (P Q : Pattern side a) (d : ℕ)

def wordCut (ha : 0 < a) (P : Pattern side a) (d : ℕ) : Prefix side a where
  columns c := headPrefix (P.1 c.1 c.2) (d - (orderedColumns side ha).idxOf c * (a+1))
  outside o :=
    if o ∈ (orderedOutside side a).take (d - (orderedColumns side ha).length * (a+1))
    then some (decide (P.2 o)) else none

private def columnPart (ha : 0 < a) (P : Pattern side a) :=
  (orderedColumns side ha).flatMap fun c => List.ofFn (letters (P.1 c.1 c.2))

private def bitPart (P : Pattern side a) : List (Letter a) :=
  (orderedOutside side a).map fun o => .inr (decide (P.2 o))

private theorem columnPart_length :
    (columnPart ha P).length = (orderedColumns side ha).length * (a+1) := by
  simp only [columnPart,List.length_flatMap,List.length_ofFn,List.map_const',
    List.sum_replicate,smul_eq_mul]

private theorem parts :
    (slotList side ha).map (read P) = columnPart ha P ++ bitPart P := by
  rw [slotList,List.map_append,List.map_flatMap,List.map_map]
  apply congrArg₂ (· ++ ·)
  · apply congrArg ((orderedColumns side ha).flatMap)
    funext c
    rw [List.map_ofFn]
    rfl
  · rfl

private theorem column_cut :
    (columnPart ha Q).take d = (columnPart ha P).take d ↔
      ∀ c, ((wordCut ha P d).columns c).accepts (Q.1 c.1 c.2) := by
  have nd : (orderedColumns side ha).Nodup := by
    let _ := LinearOrder.lift' _ (columnKey_injective (side := side) ha)
    exact sort_nodup _ _
  rw [columnPart,columnPart,take_blocks_iff _ nd _ _ (m := a+1)
    (fun _ => List.length_ofFn) (fun _ => List.length_ofFn)]
  simp only [wordCut,headPrefix_iff,orderedColumns,mem_inKeyOrder,forall_const]

private theorem bit_cut :
    (bitPart Q).take (d - (orderedColumns side ha).length * (a+1)) =
      (bitPart P).take (d - (orderedColumns side ha).length * (a+1)) ↔
      ∀ o, permits ((wordCut ha P d).outside o) (Q.2 o) := by
  rw [bitPart,bitPart,← List.map_take,← List.map_take,List.map_inj_left]
  apply forall_congr'
  intro o
  simp only [wordCut]
  split <;> simp_all [permits,decide_eq_decide]

theorem wordCut_iff :
    (wordCut ha P d).accepts Q ↔ (patternWord ha Q).take d = (patternWord ha P).take d := by
  rw [Prefix.accepts,← column_cut,← bit_cut]
  simp only [patternWord,List.take_append,List.length_map,List.append_cancel_right_eq]
  rw [parts ha Q,parts ha P,List.take_append,List.take_append,
    columnPart_length,columnPart_length]
  exact ⟨fun h => congrArg₂ (· ++ ·) h.1 h.2,
    fun h => List.append_inj h (by simp only [List.length_take,columnPart_length])⟩

end GraphCounting.Wilf.Insertion.Strip
