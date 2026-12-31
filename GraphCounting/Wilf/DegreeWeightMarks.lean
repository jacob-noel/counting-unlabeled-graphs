module

public import GraphCounting.Wilf.DegreeWeightStrips

/-! # Reading marks of either sign

The row labels come from a full block of fixed points. Its side bit
decides whether to read edges or nonedges. In each singleton column
the sole marked index gives back the assigned row.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost Reflection.Machine
open scoped Classical

variable {n a : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}
    (R : Record side a) (B : Block side a)

def matrixOf (R : Record side a) := board (realize side a R).val

theorem rowLabel (i : Fin a) :
    (rowBlock B).2.getD i.val 0 = (vertex B i).val := by
  rw [List.getD_eq_getElem _ _ (by rw [show (rowBlock B).2.length = a from List.length_ofFn]; exact i.isLt)]
  simp only [rowBlock,List.getElem_ofFn]

private theorem marked_iff (b : Bool) (p q : Prop) [Decidable p] (cell : p ↔ (q ↔ b = false)) :
    (!decide (decide p = b)) = true ↔ q := by
  cases b <;> simp_all

theorem columnMarks_mem (v : Column B) (i : Fin a) :
    i.val ∈ columnMarks (matrixOf R) (rowBlock B) v.val.val ↔ i ∈ mask R.1 R.2 B v := by
  have size : (rowBlock B).2.length = a := List.length_ofFn
  rw [columnMarks,List.mem_filter,List.mem_range,size,and_iff_right i.isLt,
    rowLabel,matrixOf,read_board]
  have cell : (realize side a R).val.Adj (vertex B i) v.val ↔
      (i ∈ mask R.1 R.2 B v ↔ B.1 = false) := by
    change orbitBits (realize side a R) (cellOrbit (⟨B,v⟩,i)) ↔ _
    rw [orbit_bits,bits_cell]
  change (!decide (decide _ = B.1)) = true ↔ _
  exact marked_iff _ _ _ cell

theorem columnMarks_size (v : Column B) :
    (columnMarks (matrixOf R) (rowBlock B) v.val.val).length = 1 ↔ R.1.1 B v = none := by
  let L := columnMarks (matrixOf R) (rowBlock B) v.val.val
  have eq : L.toFinset = (mask R.1 R.2 B v).image Fin.val := by
    ext j
    rw [List.mem_toFinset,mem_image]
    constructor
    · intro hj
      have lt := List.mem_range.mp (List.mem_filter.mp hj).1
      change j < (rowBlock B).2.length at lt
      rw [show (rowBlock B).2.length = a from List.length_ofFn] at lt
      exact ⟨⟨j,lt⟩,(columnMarks_mem R B v ⟨j,lt⟩).mp hj,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact (columnMarks_mem R B v i).mpr hi
  rw [← List.toFinset_card_of_nodup (show L.Nodup from List.nodup_range.filter _),
    eq,card_image_of_injective _ Fin.val_injective,← symbol_mask R.1 R.2 B v]
  unfold symbol
  split <;> simp_all

theorem columnMarks_star (v : Stars R.1 B) :
    columnMarks (matrixOf R) (rowBlock B) v.val.val.val = [(R.2 B v).val] := by
  have size := (columnMarks_size R B v.val).mpr v.property
  have mem := (columnMarks_mem R B v.val (R.2 B v)).mpr (by simp only [mask_star,mem_singleton])
  obtain ⟨i,eq⟩ := List.length_eq_one_iff.mp size
  rw [eq,List.mem_singleton] at mem
  rw [eq,mem]

/-- All variable marks at a row are exactly the stars in its strip
assigned to that row. This equality is in mark counts for both signs. -/
theorem rowCharge (i : Fin a) :
    charge n B.1 (Reflection.Machine.degree n (matrixOf R) (vertex B i).val) =
      baseMarks R.1 (row B i) + hits (R.2 B) i := by
  rw [matrixOf,degree_eq,
    ← degree_at (c := row B i) (realize side a R).property rfl]
  have eq := charge_split R.1 R.2 (row B i)
  rw [(on_side B i).2] at eq
  rw [eq, sum_eq_single_of_mem B (mem_univ _)]
  · have same (v : Stars R.1 B) : row B (R.2 B v) = row B i ↔ R.2 B v = i :=
      ⟨fun h => congrArg Prod.snd (inject_row (a₁ := (B,R.2 B v)) (a₂ := (B,i)) h),
        fun h => congrArg (row B) h⟩
    simp [same,hits]
  · intro D _ ne
    refine sum_eq_zero fun v _ => ite_eq_right fun h => ne ?_
    exact congrArg Prod.fst (inject_row (a₁ := (D,R.2 D v)) (a₂ := (B,i)) h)

end GraphCounting.Wilf.Degrees.Reserve.Machine
