module

public import GraphCounting.Wilf.DegreePatternParts

/-! # From local validity to a completing pattern

The untouched columns, outside bits and padding are independent. We
choose one completion of each legal slice to prove existence. The
machine only checks the slices and never makes these choices.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def legalBit (s : List ℕ) := decide (s = [] ∨ s = [0] ∨ s = [1])

def legalParts (test : List ℕ → Bool) (n a cols outs : ℕ) (u : List ℕ) : Bool :=
  let v := u.drop (cols * (a+1))
  let pad := v.drop outs
  ((List.range cols).all fun i => test (piece u (a+1) i)) &&
    ((List.range outs).all fun i => legalBit (piece v 1 i)) &&
    decide ((List.replicate (padLength n a cols outs) 0).take pad.length = pad)

private theorem legalBit_iff (s : List ℕ) :
    legalBit s = true ↔ ∃ p : Prop, agreesUpTo [if p then 1 else 0] s := by
  rw [legalBit,decide_eq_true_eq]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨False,rfl⟩
    · exact ⟨False,by simp [agreesUpTo]⟩
    · exact ⟨True,by simp [agreesUpTo]⟩
  · rintro ⟨p,h⟩
    cases s with
    | nil => exact Or.inl rfl
    | cons x xs =>
      have eq : [if p then 1 else 0] = x :: xs := by simpa [agreesUpTo] using h
      rw [← eq]
      split <;> simp

private theorem range_all_iff {ι : Type} [Fintype ι] [BEq ι] [LawfulBEq ι] {key : ι → ℕ}
    (inj : Function.Injective key) (test : ℕ → Bool) :
    ((List.range (inKeyOrder inj).length).all test = true) ↔
      ∀ i, test ((inKeyOrder inj).idxOf i) = true := by
  have nd : (inKeyOrder inj).Nodup := by
    let _ := LinearOrder.lift' _ inj
    exact sort_nodup _ _
  rw [List.all_eq_true]
  constructor
  · exact fun ok i => ok _ (List.mem_range.mpr (List.idxOf_lt_length_of_mem (mem_inKeyOrder _ i)))
  · intro ok j mem
    have lt := List.mem_range.mp mem
    have result := ok (inKeyOrder inj)[j]
    rw [nd.idxOf_getElem j lt] at result
    exact result

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a)

theorem keys_lengths :
    (columnKeys n a (header b)).length = (orderedColumns b.2 ha).length ∧
    (outsideKeys n a (header b)).length = (orderedOutside b.2 a).length := by
  constructor
  · rw [columnKeys_eq b ha,orderedColumns,← map_inKeyOrder (columnKey_injective ha),
      List.length_map]
  · rw [outsideKeys_eq,orderedOutside,← map_inKeyOrder
      (key := fun o : Outside b.2 a => orbitCode o.val)
      (orbitCode_injective.comp Subtype.val_injective),List.length_map]

theorem legalParts_iff (test : List ℕ → Bool)
    (ht : ∀ s, test s = true ↔ ∃ t : Symbol a, agreesUpTo (columnDigits t) s)
    (u : List ℕ) :
    legalParts test n a (columnKeys n a (header b)).length
      (outsideKeys n a (header b)).length u = true ↔
        ∃ P : Pattern b.2 a, agreesUpTo (numericWord b ha P) u := by
  rw [(keys_lengths b ha).1,(keys_lengths b ha).2]
  simp only [legalParts,Bool.and_eq_true,orderedColumns,orderedOutside,range_all_iff,
    ht,legalBit_iff,word_parts_iff]
  constructor
  · rintro ⟨⟨cols,bits⟩,pad⟩
    choose s hs using cols
    choose t ht' using bits
    have last := of_decide_eq_true pad
    exact ⟨⟨fun B c => s ⟨B,c⟩,t⟩,hs,ht',last⟩
  · rintro ⟨P,hc,hb,hp⟩
    exact ⟨⟨fun c => ⟨_,hc c⟩,fun o => ⟨_,hb o⟩⟩,decide_eq_true hp⟩

end GraphCounting.Wilf.Degrees.Reserve.Machine
