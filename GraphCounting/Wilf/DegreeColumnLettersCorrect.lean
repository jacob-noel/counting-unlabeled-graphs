module

public import GraphCounting.Wilf.DegreeColumnLetters

/-! # Agreement of a column stream with the pattern word

The ordered marks of a non-singleton column recover the same first
pair as the abstract symbol. For a star, the location of its mark
never enters the code.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Reflection.Machine
open scoped Classical

variable {n a : ℕ} {marks : List ℕ}

private theorem head_le {x y : ℕ} (sorted : (x :: marks).Pairwise (· < ·))
    (hy : y ∈ x :: marks) : x ≤ y := by
  rcases List.mem_cons.mp hy with rfl | mem
  · exact le_rfl
  · exact ((List.pairwise_cons.mp sorted).1 y mem).le

/-- A pair determined by the initial segment of a sorted mask is
exactly the pair read at positions zero and one. -/
private theorem first_two {i j : ℕ} (lt : i < j) (sorted : marks.Pairwise (· < ·))
    (early : ∀ r ≤ j, r ∈ marks ↔ r = i ∨ r = j) :
    marks.getD 0 0 = i ∧ marks.getD 1 0 = j := by
  have hi := (early i lt.le).mpr (Or.inl rfl)
  have hj := (early j le_rfl).mpr (Or.inr rfl)
  cases marks with
  | nil => simp at hi
  | cons x xs =>
    have xi := head_le sorted hi
    have e := ((early x (xi.trans lt.le)).mp List.mem_cons_self).resolve_right
      (ne_of_lt (lt_of_le_of_lt xi lt))
    subst x
    have mem := (List.mem_cons.mp hj).resolve_left lt.ne'
    cases xs with
    | nil => simp at mem
    | cons y ys =>
      obtain ⟨later,ordered⟩ := List.pairwise_cons.mp sorted
      have iy := later y List.mem_cons_self
      have yj := head_le ordered mem
      exact ⟨rfl,((early y yj).mp (List.mem_cons_of_mem _ List.mem_cons_self)).resolve_left iy.ne'⟩

theorem markedStream_eq (m : Finset (Fin a)) (size : marks.length = m.card)
    (mem : ∀ i : Fin a, i.val ∈ marks ↔ i ∈ m) (sorted : marks.Pairwise (· < ·)) :
    markedStream a marks = List.ofFn (fun i => letterCode (Insertion.Strip.letters (symbol m) i)) := by
  have code : leadingCode a marks = letterCode (.inl (head (symbol m))) ∧
      ∀ r : Fin a, trailingBit marks r.val = trailing (symbol m) r := by
    by_cases large : 2 ≤ m.card
    · let i := (firstPair m large).choose
      let j := (firstPair m large).choose_spec.choose
      obtain ⟨lt,early⟩ := (firstPair m large).choose_spec.choose_spec
      have first : marks.getD 0 0 = i.val ∧ marks.getD 1 0 = j.val := by
        apply first_two lt sorted
        intro r le
        let x : Fin a := ⟨r,lt_of_le_of_lt le j.isLt⟩
        rw [mem x,early x le]
        simp only [← Fin.val_inj]
        rfl
      have ne : m.card ≠ 1 := by omega
      simp only [symbol,dite_eq_right ne,head,dite_eq_left large,trailing]
      constructor
      · rw [leadingCode,size,ite_eq_left large,first.1,first.2]
        rfl
      intro r
      apply Bool.eq_iff_iff.mpr
      simp only [trailingBit,size,first.2,Bool.and_eq_true,decide_eq_true_eq,large,true_and,
        List.any_eq_true,exists_eq_right,mem]
      rfl
    · by_cases one : m.card = 1
      · simp [leadingCode,trailingBit,size,one,symbol,head,letterCode,trailing]
      · simp [leadingCode,trailingBit,size,one,large,symbol,head,letterCode,trailing]
  rw [markedStream,List.ofFn_succ]
  refine congrArg₂ List.cons code.1 (range_map ?_)
  intro i
  rw [code.2]
  simp only [Insertion.Strip.letters,Fin.cases_succ,letterCode]

theorem columnStream_eq (b : Table.Sides n) (ha : 0 < a) (R : Record b.2 a)
    (c : AllColumns b.2 a) :
    columnStream n a (header b) (matrixOf R) (columnKey ha c) =
      List.ofFn (fun i => letterCode (Insertion.Strip.letters (R.1.1 c.1 c.2) i)) := by
  rw [columnStream,keyBlock_eq,columnKey_mod,← symbol_mask R.1 R.2 c.1 c.2]
  apply markedStream_eq _ _ (columnMarks_mem R c.1 c.2) (List.pairwise_lt_range.filter _)
  have nd : (columnMarks (matrixOf R) (rowBlock c.1) c.2.val.val).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd,
    ← card_image_of_injective _ Fin.val_injective]
  apply congrArg card
  ext j
  rw [List.mem_toFinset,mem_image]
  constructor
  · intro hj
    have lt := List.mem_range.mp (List.mem_filter.mp hj).1
    change j < (rowBlock c.1).2.length at lt
    rw [show (rowBlock c.1).2.length = a from List.length_ofFn] at lt
    exact ⟨⟨j,lt⟩,(columnMarks_mem R c.1 c.2 ⟨j,lt⟩).mp hj,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact (columnMarks_mem R c.1 c.2 i).mpr hi

end GraphCounting.Wilf.Degrees.Reserve.Machine
