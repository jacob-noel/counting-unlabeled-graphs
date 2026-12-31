module

public import GraphCounting.Wilf.DegreeWeightStrips
public import GraphCounting.Wilf.DegreeWeightLayoutCorrect

/-! # Degree tests outside the rows of §11.2

A row is a fixed point, so its cycle consists of that one label. On
every other cycle, testing the labels individually gives exactly the
single Boolean factor in the product over cycles.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Insertion.Cost Reflection.Machine
open scoped Classical

variable {n a : ℕ} {bits : List Bool}

/-- A label is exempt from this pass precisely when its degree is
handled by one of the strip tables. -/
private theorem row_iff (b : Table.Sides n) (v : Fin n) :
    ((rowBlocks n a (header b)).any fun B => B.2.any fun i => decide (i = v.val)) = true ↔
      classOf (Table.rep b.1) v ∈ Set.range (fun p : Block b.2 a × Fin a => row p.1 p.2) := by
  simp only [List.any_eq_true,(rowBlocks_perm b a).mem_iff,List.mem_map,mem_toList,mem_univ,true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨B,rfl⟩,_,h,rfl⟩
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
    exact ⟨(B,i),congrArg (classOf _) (Fin.ext eq)⟩
  · rintro ⟨⟨B,i⟩,h⟩
    have eq := fixed_class (on_side B i).1 h
    exact ⟨rowBlock B,⟨B,rfl⟩,v.val,List.mem_ofFn.mpr ⟨i,congrArg Fin.val eq⟩,rfl⟩

private theorem other_pass_iff (len : bits.length = n) (b : Table.Sides n)
    (R : Record b.2 a) :
    otherPass bits (header b) (board (realize b.2 a R).val) (rowBlocks n a (header b)) = true ↔
      ∀ c : Other b.2 a, degreeAt R.1 c.val 0 ∈ sideSet n (allowedSet bits) (b.2 c.val) := by
  let F := realize b.2 a R
  have test (v : Fin n) (c : Other b.2 a) (eq : classOf (Table.rep b.1) v = c.val) :
      (let d := degree n (board F.val) v.val
       bits.getD d false && decide (high n d = (header b).2.getD v.val false)) = true ↔
        degreeAt R.1 c.val 0 ∈ sideSet n (allowedSet bits) (b.2 c.val) := by
    dsimp only
    rw [degree_eq,header_side,eq,← degree_at F.property eq,degree_other R.1 R.2 c,
      Bool.and_eq_true,bit_iff,decide_eq_true_eq,sideSet,mem_filter]
  rw [otherPass,len,List.all_eq_true]
  constructor
  · intro h c
    have pass := h c.val.out.val (List.mem_range.mpr c.val.out.isLt)
    rw [Bool.or_eq_true,row_iff b,classOf_out] at pass
    exact (test _ c (classOf_out _ _)).mp (pass.resolve_left c.property)
  · intro h i hi
    let v : Fin n := ⟨i,List.mem_range.mp hi⟩
    rw [Bool.or_eq_true,row_iff b v]
    exact or_iff_not_imp_left.mpr fun notRow => (test v ⟨_,notRow⟩ rfl).mpr (h _)

theorem otherPass_eq (len : bits.length = n) (b : Table.Sides n)
    (R : Record b.2 a) :
    (if otherPass bits (header b) (board (realize b.2 a R).val) (rowBlocks n a (header b))
      then 1 else 0) =
      fixedWeight R.1 (indicator b.2 (allowedSet bits)) := by
  simp only [fixedWeight,indicator,Fintype.prod_boole,other_pass_iff len b R]

end GraphCounting.Wilf.Degrees.Reserve.Machine
