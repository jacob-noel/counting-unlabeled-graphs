module

public import GraphCounting.Wilf.DegreeWeightStars
public import GraphCounting.Wilf.DegreeWeightOther

/-! # Evaluating the integer degree tests

The empty prefix leaves all stars available to the row recurrence.
The product of its answers, with the remaining degrees checked once,
is the value of the full pattern in (11.2).
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost
open scoped Classical

variable {n a : ℕ} {bits : List Bool} (len : bits.length = n)
  (b : Table.Sides n) (R : Record b.2 a)

include len

theorem stripCount_eq (B : Block b.2 a) :
    completions bits (stripInput n (header b) (matrixOf R) (rowBlock B)) [] =
      rowTable (Fintype.card (Stars R.1 B)) a (rowWeight R.1 (indicator b.2 (allowedSet bits)) B)
        (Fin.last (Fintype.card (Stars R.1 B))) := by
  let s := stripInput n (header b) (matrixOf R) (rowBlock B)
  have height : s.2.length = a := by simp [s,stripInput,stripRows,rowBlock]
  have width : free s.1 [] = Fintype.card (Stars R.1 B) := by
    simpa [free,s,stripInput] using starColumns_length b R B
  change DP.count (free s.1 []) (tests bits s []) = _
  rw [width]
  refine Eq.trans (DP.count_eq (l := Fintype.card (Stars R.1 B)) (fun i j => degreeAt R.1 (row B i) j ∈
    sideSet n (allowedSet bits) (b.2 (row B i))) ?_ ?_) ?_
  · simp only [tests,List.length_map,List.length_range,height]
  · intro i j hj
    rw [tests_get _ _ _ (height.symm ▸ i.isLt) (hj.trans_eq width.symm),
      stripRows_get b R B,allowed_iff]
    simp [used,degreeAt,len,(on_side B i).2]
  · congr 2
    funext i j
    simp only [rowWeight,indicator]
    split <;> simp_all

theorem patternValue_eq :
    patternValue bits (header b) (matrixOf R) (rowBlocks n a (header b)) =
      evaluate R.1 (indicator b.2 (allowedSet bits)) := by
  rw [patternValue,count,List.map_map,evaluate]
  apply congrArg₂ (· * ·)
  · rw [len,((rowBlocks_perm b a).map _).prod_eq,List.map_map,
      ← List.prod_toFinset _ (nodup_toList _),toList_toFinset]
    exact prod_congr rfl fun B _ => stripCount_eq len b R B
  · exact otherPass_eq len b R

end GraphCounting.Wilf.Degrees.Reserve.Machine
