module

public import GraphCounting.Wilf.DegreeColumnOrderMachine
public import GraphCounting.Wilf.DegreeWeightMarks
public import GraphCounting.Wilf.DegreeWord

/-! # Reading the letters of a column from the matrix

At a given key we look up the strip by its first row, then read the
marked rows in increasing order. The leading letter records an empty
column, a star, or the first two marks. Only positions strictly after
the second mark can contribute a nonzero trailing bit.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Reflection.Machine

variable {n a : ℕ}

/-- Numeric alphabet for the padded pattern word. -/
def letterCode : Letter a → ℕ
  | .inr bit => if bit then 1 else 0
  | .inl (some none) => 2
  | .inl none => 3
  | .inl (some (some (i,j))) => 4 + (i.val*a + j.val)

theorem letterCode_injective : Function.Injective (letterCode (a := a)) := by
  rintro ((_ | (_ | ⟨i,j⟩)) | (_|_)) ((_ | (_ | ⟨r,s⟩)) | (_|_)) eq <;>
    simp only [letterCode,Bool.false_eq_true,ite_false,ite_true] at eq ⊢ <;>
    try omega
  have pair := Nat.add_left_cancel eq
  have fst := congrArg (· / a) pair
  have pos := Nat.zero_lt_of_lt j.isLt
  rw [Nat.mul_comm i.val,Nat.mul_comm r.val,Nat.mul_add_div pos,Nat.mul_add_div pos,
    Nat.div_eq_of_lt j.isLt,Nat.div_eq_of_lt s.isLt,add_zero,add_zero] at fst
  cases Fin.ext fst
  cases Fin.ext (Nat.add_left_cancel pair)
  rfl

def keyBlock (n a : ℕ) (h : Header) (key : ℕ) : RowBlock :=
  ((rowBlocks n a h).filter fun B => decide (stripKey n B = key / n)).getD 0 (false,[])

def leadingCode (a : ℕ) (marks : List ℕ) : ℕ :=
  if 2 ≤ marks.length then 4 + (marks.getD 0 0 * a + marks.getD 1 0)
  else if marks.length = 1 then 3 else 2

def trailingBit (marks : List ℕ) (i : ℕ) : Bool :=
  decide (2 ≤ marks.length) && decide (marks.getD 1 0 < i) &&
    marks.any fun j => decide (j = i)

def markedStream (a : ℕ) (marks : List ℕ) : List ℕ :=
  leadingCode a marks :: (List.range a).map fun i => if trailingBit marks i then 1 else 0

def columnStream (n a : ℕ) (h : Header) (G : Board) (key : ℕ) : List ℕ :=
  markedStream a (columnMarks G (keyBlock n a h key) (key % n))

section Correctness

open scoped Classical

theorem keyBlock_eq (b : Table.Sides n) (ha : 0 < a) (c : AllColumns b.2 a) :
    keyBlock n a (header b) (columnKey ha c) = rowBlock c.1 := by
  let L := (rowBlocks n a (header b)).filter fun B => decide (stripKey n B = columnKey ha c / n)
  have first (B : Block b.2 a) :
      stripKey n (rowBlock B) = (if B.1 then n else 0) + (vertex B ⟨0,ha⟩).val := by
    rw [stripKey,rowLabel B ⟨0,ha⟩]
    rfl
  have member (D : RowBlock) : D ∈ L ↔ D = rowBlock c.1 := by
    rw [List.mem_filter,(rowBlocks_perm b a).mem_iff,List.mem_map,decide_eq_true_eq,columnKey_div]
    constructor
    · rintro ⟨⟨B,_,rfl⟩,eq⟩
      rw [first] at eq
      have label : vertex B ⟨0,ha⟩ = vertex c.1 ⟨0,ha⟩ := by
        apply Fin.ext
        split_ifs at eq <;> omega
      have pair : (B, (⟨0,ha⟩ : Fin a)) = (c.1, (⟨0,ha⟩ : Fin a)) :=
        inject_row (congrArg (classOf _) label)
      exact congrArg rowBlock (congrArg Prod.fst pair)
    · rintro rfl
      exact ⟨⟨c.1,mem_toList.mpr (mem_univ _),rfl⟩,first _⟩
  have pos := List.length_pos_of_mem ((member _).mpr rfl)
  change L.getD 0 (false,[]) = _
  rw [List.getD_eq_getElem _ _ pos]
  exact (member _).mp (List.getElem_mem _)

end Correctness

end GraphCounting.Wilf.Degrees.Reserve.Machine
