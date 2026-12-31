module

public import GraphCounting.Wilf.DegreeSlotOrder
import Mathlib.Data.List.GetD

/-! # Words for the pattern tree

The first two marked rows form one letter. Only the later bits need
to be read separately. We pad the unused slots so that every pattern
at a fixed order has the same word length.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

abbrev Letter (a : ℕ) := Option (Option (Fin a × Fin a)) ⊕ Bool

/-- The first two marks determine every bit through the second one. -/
theorem firstPair (m : Finset (Fin a)) (large : 2 ≤ m.card) :
    ∃ i j, i < j ∧ ∀ r ≤ j, r ∈ m ↔ r = i ∨ r = j := by
  let i := m.min' (card_pos.mp (by omega))
  have hi : i ∈ m := min'_mem _ _
  let t := m.erase i
  have ht : t.Nonempty := card_pos.mp (by unfold t; rw [card_erase_of_mem hi]; omega)
  let j := t.min' ht
  have hj : j ∈ t := min'_mem _ _
  obtain ⟨ne,mem⟩ := mem_erase.mp hj
  refine ⟨i,j,lt_of_le_of_ne (min'_le _ _ mem) ne.symm,fun r le => ⟨fun hr => ?_,?_⟩⟩
  · by_cases e : r = i
    · exact Or.inl e
    · exact Or.inr (le.antisymm (min'_le t r (mem_erase.mpr ⟨e,hr⟩)))
  · rintro (rfl|rfl) <;> assumption

def head (s : Symbol a) : Option (Option (Fin a × Fin a)) :=
  match s with
  | none => none
  | some m =>
    if h : 2 ≤ m.val.card then
      some (some ((firstPair m.val h).choose, (firstPair m.val h).choose_spec.choose))
    else some none

def trailing (s : Symbol a) (r : Fin a) : Bool :=
  match s, head s with
  | some m, some (some (_,j)) => decide (j < r ∧ r ∈ m.val)
  | _, _ => false

def unpack (q : Option (Option (Fin a × Fin a))) (bits : Fin a → Bool) :
    Option (Finset (Fin a)) :=
  q.map fun u => match u with
    | none => ∅
    | some (i,j) => univ.filter fun r => if r ≤ j then r = i ∨ r = j else bits r

theorem unpack_head (s : Symbol a) :
    unpack (head s) (trailing s) = s.map Subtype.val := by
  cases s with
  | none => rfl
  | some m =>
    by_cases h : 2 ≤ m.val.card
    · let j := (firstPair m.val h).choose_spec.choose
      have hpair := (firstPair m.val h).choose_spec.choose_spec.2
      simp only [unpack,trailing,head,dite_eq_left h,Option.map_some,Option.some.injEq]
      ext r
      by_cases le : r ≤ j
      · simp [le,hpair r le,j]
      · simp [le,lt_of_not_ge le,j]
    · have ne := m.property
      have eq : m.val = ∅ := card_eq_zero.mp (by omega)
      simp [unpack,head,eq]

def letters (s : Symbol a) : Fin (a+1) → Letter a :=
  Fin.cases (.inl (head s)) fun r => .inr (trailing s r)

theorem letters_injective : Function.Injective (letters (a := a)) := by
  intro s t e
  have h : head s = head t := Sum.inl.inj (congrFun e 0)
  have g : trailing s = trailing t := by
    funext r
    exact Sum.inr.inj (by simpa only [letters,Fin.cases_succ] using congrFun e r.succ)
  have eq := (unpack_head s).symm.trans ((congrArg₂ unpack h g).trans (unpack_head t))
  cases s <;> cases t <;> simp [Subtype.ext_iff] at eq ⊢
  exact eq

def read (P : Pattern side a) : Slots side a → Letter a :=
  Sum.elim (fun v => letters (P.1 v.1.1 v.1.2) v.2) (fun o => .inr (decide (P.2 o)))

theorem read_injective : Function.Injective (read (side := side) (a := a)) := by
  intro p q e
  apply Prod.ext
  · exact funext fun B => funext fun v => letters_injective (funext fun i =>
      congrFun e (.inl (⟨B,v⟩,i)))
  · funext o
    simpa [read] using congrFun e (.inr o)

theorem length_bound (ha : 0 < a) :
    Fintype.card (Slots side a) ≤ 2*n.choose 2 := by
  have ho : Fintype.card (Outside side a) ≤ ∑ o : Outside side a, size o.val :=
    by simpa using sum_le_sum (s := univ) (fun (o : Outside side a) _ => show 1 ≤ size o.val from size_pos o.val)
  have hc := Nat.mul_le_mul_left (Fintype.card (AllColumns side a)) ha
  rw [← size_partition side a, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ]
  omega

theorem slot_lt (ha : 0 < a) (v : Slots side a) :
    (slotList side ha).idxOf v < (slotList side ha).length :=
  List.idxOf_lt_length_of_mem (mem_slotList ha v)

/-- The position of a choice in label order, before the final padding. -/
def slots (side : Cycles σ → Bool) (ha : 0 < a) :
    Slots side a ↪ Fin (2*n.choose 2+1) where
  toFun v := ⟨_,(slot_lt ha v).trans_le
    ((slotList_length ha).trans_le ((length_bound ha).trans (Nat.le_succ _)))⟩
  inj' := by
    intro u v eq
    have same := congrArg Fin.val eq
    change (slotList side ha).idxOf u = (slotList side ha).idxOf v at same
    exact (List.getElem_idxOf (slot_lt ha u)).symm.trans (by
      simp only [same,List.getElem_idxOf])

def patternWord (ha : 0 < a) (P : Pattern side a) :=
  let L := (slotList side ha).map (read P)
  L ++ List.replicate (2*n.choose 2+1-L.length) (.inr false)

theorem patternWord_length (ha : 0 < a) (P : Pattern side a) :
    (patternWord ha P).length = 2*n.choose 2+1 := by
  simp only [patternWord,List.length_append,List.length_replicate,List.length_map,slotList_length]
  exact Nat.add_sub_of_le ((length_bound ha).trans (Nat.le_succ _))

theorem read_slot (ha : 0 < a) (P : Pattern side a) (v : Slots side a) :
    (patternWord ha P).getD (slots side ha v).val (.inr false) = read P v := by
  have lt : (slots side ha v).val < ((slotList side ha).map (read P)).length := by
    rw [List.length_map]
    exact slot_lt ha v
  rw [patternWord,List.getD_append _ _ _ _ lt,List.getD_eq_getElem _ _ lt,List.getElem_map]
  exact congrArg (read P) (List.getElem_idxOf (slot_lt ha v))

theorem patternWord_injective (ha : 0 < a) :
    Function.Injective (patternWord (side := side) ha) := by
  intro p q e
  apply read_injective
  funext v
  rw [← read_slot ha p v,← read_slot ha q v,e]

end GraphCounting.Wilf.Insertion.Strip
