module

public import GraphCounting.Wilf.InsertionStripPatterns

/-! # Column symbols, trailing bits and sums of completions

An undecided row contributes the sum of its two weights. Reading a pair
fixes all marks through its second row, leaving a free suffix. A star
is the only case where one must sum over the location of one mark.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a : ℕ} {A : Type} [CommSemiring A]

/-- A pair and a possibly incomplete string of following bits. -/
structure PairHead (a : ℕ) where
  i : Fin a
  j : Fin a
  ordered : i < j
  tail : List Bool
  bound : j.val + 1 + tail.length ≤ a

def PairHead.bit (p : PairHead a) (r : Fin a) : Option Bool :=
  if r ≤ p.j then some (decide (r = p.i ∨ r = p.j))
  else p.tail[r.val-(p.j.val+1)]?

def PairHead.allows (p : PairHead a) (r : Fin a) (marked : Prop) :=
  ∀ b, p.bit r = some b → (marked ↔ b = true)

theorem PairHead.large (p : PairHead a) (m : Finset (Fin a))
    (h : ∀ r, p.allows r (r ∈ m)) : 2 ≤ m.card := by
  have hi := (h p.i true (by simp [bit,p.ordered.le])).mpr rfl
  have hj := (h p.j true (by simp [bit])).mpr rfl
  have sub : {p.i,p.j} ⊆ m := insert_subset hi (singleton_subset_iff.mpr hj)
  exact (card_pair p.ordered.ne).symm.trans_le (card_le_card sub)

inductive ColumnPrefix (a : ℕ)
  | free
  | empty
  | star
  | pair (p : PairHead a)

/-- A star is the only symbol compatible with a singleton. -/
def ColumnPrefix.accepts (p : ColumnPrefix a) (s : Symbol a) : Prop :=
  match p with
  | .free => True
  | .empty => ∃ m, s = some m ∧ m.val = ∅
  | .star => s = none
  | .pair q => ∃ m, s = some m ∧ ∀ r, q.allows r (r ∈ m.val)

theorem accepts_empty (m : Finset (Fin a)) :
    ColumnPrefix.empty.accepts (symbol m) ↔ m = ∅ := by
  by_cases e : m.card = 1
  · have h : m ≠ ∅ := fun h => by simp [h] at e
    simp [ColumnPrefix.accepts, symbol, e, h]
  · simp [ColumnPrefix.accepts, symbol, e]

theorem accepts_star (m : Finset (Fin a)) :
    ColumnPrefix.star.accepts (symbol m) ↔ m.card = 1 := by
  by_cases e : m.card = 1 <;> simp [ColumnPrefix.accepts, symbol, e]

theorem accepts_pair (q : PairHead a) (m : Finset (Fin a)) :
    (ColumnPrefix.pair q).accepts (symbol m) ↔ ∀ r, q.allows r (r ∈ m) := by
  by_cases e : m.card = 1
  · have h : ¬∀ r, q.allows r (r ∈ m) := fun p => by have := q.large m p; omega
    simp [ColumnPrefix.accepts, symbol, e, h]
  · simp [ColumnPrefix.accepts, symbol, e]

/-- Mask read from the bits of edge presence. -/
def readMask (b : Bool) (f : Fin a → Prop) :=
  univ.filter (fun r => f r ↔ b = false)

@[simp] theorem mem_readMask (b : Bool) (f : Fin a → Prop) (r : Fin a) :
    r ∈ readMask b f ↔ (f r ↔ b = false) := by simp [readMask]

def single (b : Bool) (i r : Fin a) : Prop := r = i ↔ b = false

theorem mask_single (b : Bool) (i : Fin a) : readMask b (single b i) = {i} := by
  ext r
  cases b <;> simp [single]

theorem mask_injective (b : Bool) : Function.Injective (readMask (a := a) b) := by
  intro f g e
  funext r
  have h := Finset.ext_iff.mp e r
  apply propext
  cases b
  · simpa using h
  · apply not_iff_not.mp; simpa using h

/-- Independent binary choices, including forced and impossible tests. -/
def factor (ok : Prop → Prop) (w : Prop → A) : A :=
  (if ok False then w False else 0) + (if ok True then w True else 0)

theorem factor_sum (ok : Prop → Prop) (w : Prop → A) :
    factor ok w = ∑ b : Prop, if ok b then w b else 0 := by
  rw [← Equiv.sum_comp Equiv.propEquivBool.symm, Fintype.sum_bool]
  simp [Equiv.propEquivBool, factor, add_comm]

theorem independent {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    (ok : ∀ i, κ i → Prop) (w : ∀ i, κ i → A) :
    (∏ i, ∑ b, if ok i b then w i b else 0) =
      ∑ f : (∀ i, κ i), if ∀ i, ok i (f i) then ∏ i, w i (f i) else 0 := by
  rw [Fintype.prod_sum (fun i b => if ok i b then w i b else 0)]
  exact sum_congr rfl fun _ _ => by simp [prod_ite_zero]

/-- Polynomial-size evaluation of a column prefix. -/
def columnValue (b : Bool) (p : ColumnPrefix a) (w : Fin a → Prop → A) :=
  match p with
  | .free => ∏ i, factor (fun _ => True) (w i)
  | .empty => ∏ i, factor (fun e => ¬(e ↔ b = false)) (w i)
  | .star => ∑ i, ∏ r, w r (single b i r)
  | .pair q => ∏ i, factor (fun e => q.allows i (e ↔ b = false)) (w i)

theorem columnValue_eq (b : Bool) (p : ColumnPrefix a) (w : Fin a → Prop → A) :
    columnValue b p w = ∑ f : Fin a → Prop,
      if p.accepts (symbol (readMask b f)) then ∏ i, w i (f i) else 0 := by
  cases p with
  | free =>
    simp only [columnValue, factor_sum]
    simp [ColumnPrefix.accepts]
    simpa using Fintype.prod_sum w
  | empty =>
    simp only [columnValue, factor_sum]
    rw [independent (fun (_ : Fin a) e => ¬(e ↔ b = false)) w]
    refine sum_congr rfl fun f _ => ?_
    simp [accepts_empty, eq_empty_iff_forall_notMem]
  | pair q =>
    simp only [columnValue, factor_sum]
    rw [independent (fun i e => q.allows i (e ↔ b = false)) w]
    exact sum_congr rfl fun f _ => by simp [accepts_pair]
  | star =>
    rw [columnValue, ← sum_filter]
    refine sum_bij (fun i _ => single b i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      simp [accepts_star, mask_single]
    · intro i _ j _ e
      simpa only [mask_single, singleton_inj] using congrArg (readMask b) e
    · intro f hf
      obtain ⟨i,hi⟩ := card_eq_one.mp ((accepts_star _).mp (mem_filter.mp hf).2)
      exact ⟨i,mem_univ _,mask_injective b ((mask_single b i).trans hi.symm)⟩

end GraphCounting.Wilf.Insertion.Strip
