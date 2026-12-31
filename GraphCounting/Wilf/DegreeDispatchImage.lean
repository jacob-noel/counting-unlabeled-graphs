module

public import GraphCounting.Wilf.DegreeDispatch

/-! # Rejecting descriptions outside the image

Each local test supplies a node with the required label and a bound on
the copy index whenever the score is nonzero. Include that node into
the prepared network to recover the entire description.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision.Unrestricted
open scoped Classical

variable {bits : List Bool} {k : ℕ} (p : SignedInput bits k)

theorem dispatch_invalid (t : Label) (bad : t ∉ Set.range (label p)) :
    dispatch (bits,k,0) t = 0 := by
  obtain ⟨stage,b,r,i,xs,w⟩ := t
  dsimp only [dispatch]
  split_ifs with first grid second pattern zero third row fourth cycle last <;> try rfl
  · subst stage
    obtain ⟨head,empty⟩ := Bool.and_eq_true_iff.mp grid
    obtain ⟨a,rfl⟩ := (checkHead_iff _ _).mp head
    obtain rfl := of_decide_eq_true empty
    rw [decode_headBits]
    apply GridSplit.gridScore_invalid p
    rintro ⟨v,eq,lt⟩
    apply bad
    refine ⟨⟨GridSplit.node p v,⟨i,lt⟩⟩,?_⟩
    change gridLabel i (GridSplit.key p v) = _
    rw [eq]
    rfl
  · subst stage
    obtain ⟨head,len⟩ := Bool.and_eq_true_iff.mp pattern
    obtain ⟨a,rfl⟩ := (checkHead_iff _ _).mp head
    obtain ⟨depth,rfl⟩ := List.length_eq_one_iff.mp (of_decide_eq_true len)
    rw [decode_headBits]
    apply PatternJoin.checkedPatternScore_invalid p
    rintro ⟨x,rfl,v,eq,lt⟩
    apply bad
    refine ⟨⟨PatternJoin.preparedNode p v,⟨i,lt⟩⟩,?_⟩
    change patternLabel i (PatternJoin.key v) = _
    rw [eq]
    rfl
  · subst stage r
    obtain ⟨a,rfl⟩ := (checkHead_iff _ _).mp row
    rw [decode_headBits]
    apply RowSplit.rowScore_invalid p
    rintro ⟨v,eq,lt⟩
    apply bad
    refine ⟨⟨RowSplit.node p v,⟨i,lt⟩⟩,?_⟩
    change rowLabel i (RowSplit.key p v) = _
    rw [eq]
    rfl
  · subst stage r
    obtain ⟨s,rfl⟩ := (checkBlank_iff _ _).mp cycle
    rw [decode_headBits]
    apply CycleJoin.cycleScore_invalid p
    rintro ⟨v,eq,lt⟩
    apply bad
    refine ⟨⟨CycleJoin.node p v,⟨i,lt⟩⟩,?_⟩
    change cycleLabel i (CycleJoin.key p v) = _
    rw [eq]
    rfl
  · subst r
    simp only [Bool.and_eq_true,decide_eq_true_eq] at last
    obtain ⟨rfl,rfl⟩ := last
    apply TypeJoin.typeScore_invalid p
    rintro ⟨v,eq,lt⟩
    apply bad
    refine ⟨⟨TypeJoin.node p v,⟨i,lt⟩⟩,?_⟩
    change typeLabel bits.length i (TypeJoin.key p v) = _
    rw [eq]
    rfl

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
