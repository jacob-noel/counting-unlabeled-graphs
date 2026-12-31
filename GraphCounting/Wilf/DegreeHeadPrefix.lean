module

public import GraphCounting.Wilf.DegreeWord
public import GraphCounting.Wilf.InsertionStripColumns

/-! # From a prefix of the padded word to a column test

The head of a pair fixes every row through its second mark. The padded
slots for these rows carry no further information. Dropping them from
the observed part of the word leaves exactly the tail used in §11.3.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Insertion.Strip

open Finset
open scoped Classical

variable {a : ℕ}

/-- The caller has already read the leading letter and k row slots. -/
def observedPair (s : Symbol a) (k : ℕ) {i j : Fin a} (lt : i < j) : PairHead a where
  i := i
  j := j
  ordered := lt
  tail := ((List.ofFn (trailing s)).take k).drop (j.val+1)
  bound := by rw [List.length_drop,List.length_take,List.length_ofFn]; omega

def headPrefix (s : Symbol a) : ℕ → ColumnPrefix a
  | 0 => .free
  | k+1 =>
    match s with
    | none => .star
    | some m =>
      if h : 2 ≤ m.val.card then
        .pair (observedPair s k (firstPair m.val h).choose_spec.choose_spec.1)
      else .empty

private theorem take_ofFn_iff {α : Type} (f g : Fin a → α) (k : ℕ) :
    (List.ofFn f).take k = (List.ofFn g).take k ↔ ∀ r : Fin a, r.val < k → f r = g r := by
  constructor
  · intro h r hr
    have eq := congrArg (fun l => l[r.val]?) h
    simpa only [List.getElem?_take_of_lt hr,List.getElem?_ofFn,dite_eq_left r.isLt,
      Fin.eta,Option.some.injEq] using eq
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.length_take,List.length_ofFn,lt_min_iff] at hi
    rw [List.getElem_take,List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
    exact h ⟨i,hi.2⟩ hi.1

private theorem take_letters_iff (s t : Symbol a) (k : ℕ) :
    (List.ofFn (letters t)).take (k+1) = (List.ofFn (letters s)).take (k+1) ↔
      head t = head s ∧ ∀ r : Fin a, r.val < k → trailing t r = trailing s r := by
  rw [List.ofFn_succ,List.ofFn_succ,List.take_succ_cons,List.take_succ_cons,
    List.cons.injEq,take_ofFn_iff]
  simp only [letters,Fin.cases_zero,Fin.cases_succ,Sum.inl.injEq,Sum.inr.injEq]

/-- If two marks occur in the mask, its second mark cannot come later
than the latter of the two. -/
private theorem second_le {m : Finset (Fin a)} {i j x y : Fin a}
    (first : ∀ r ≤ j, r ∈ m ↔ r = i ∨ r = j)
    (lt : x < y) (hx : x ∈ m) (hy : y ∈ m) : j ≤ y := by
  by_contra! earlier
  have xi := ((first x (lt.trans earlier).le).mp hx).resolve_right (lt.trans earlier).ne
  have yi := ((first y earlier.le).mp hy).resolve_right earlier.ne
  exact lt.ne (xi.trans yi.symm)

private theorem head_pair_iff (m : {m : Finset (Fin a) // m.card ≠ 1})
    {i j : Fin a} (lt : i < j) :
    head (some m) = some (some (i,j)) ↔
      ∀ r ≤ j, r ∈ m.val ↔ r = i ∨ r = j := by
  constructor
  · intro eq r le
    have masks := unpack_head (some m)
    rw [eq,unpack,Option.map_some,Option.map_some,Option.some.injEq] at masks
    rw [← masks]
    simp [le]
  · intro first
    have hi := (first i lt.le).mpr (Or.inl rfl)
    have hj := (first j le_rfl).mpr (Or.inr rfl)
    have sub : {i,j} ⊆ m.val := insert_subset hi (singleton_subset_iff.mpr hj)
    have large := (card_pair lt.ne).symm.trans_le (card_le_card sub)
    let x := (firstPair m.val large).choose
    let y := (firstPair m.val large).choose_spec.choose
    obtain ⟨xy,marks⟩ := (firstPair m.val large).choose_spec.choose_spec
    have hx := (marks x xy.le).mpr (Or.inl rfl)
    have hy := (marks y le_rfl).mpr (Or.inr rfl)
    have last : y = j := (second_le marks lt hi hj).antisymm (second_le first xy hx hy)
    have start : x = i := ((first x (xy.le.trans_eq last)).mp hx).resolve_right
      (xy.trans_eq last).ne
    rw [head,dite_eq_left large]
    exact congrArg (some ∘ some) (Prod.ext start last)

/-- The row predicate used by the column product in §11.3. -/
theorem observedPair_bit (s : Symbol a) (k : ℕ) {i j : Fin a} (lt : i < j)
    (r : Fin a) :
    (observedPair s k lt).bit r =
      if r ≤ j then some (decide (r = i ∨ r = j))
      else if r.val < k then some (trailing s r) else none := by
  by_cases le : r ≤ j
  · simp only [PairHead.bit,observedPair,le,ite_true,Option.some.injEq]
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans decide_eq_true_iff.symm)
  have after : j.val+1 ≤ r.val := lt_of_not_ge le
  simp only [PairHead.bit,observedPair,ite_eq_right le,List.getElem?_drop,
    Nat.add_sub_of_le after,List.getElem?_take,List.getElem?_ofFn,dite_eq_left r.isLt,Fin.eta]

private theorem observedPair_iff (s t : Symbol a) (k : ℕ) {i j : Fin a} (lt : i < j)
    (hs : head s = some (some (i,j))) :
    (ColumnPrefix.pair (observedPair s k lt)).accepts t ↔
      head t = head s ∧ ∀ r : Fin a, r.val < k → trailing t r = trailing s r := by
  rw [hs]
  cases t with
  | none => simp [ColumnPrefix.accepts,head]
  | some m =>
    simp only [ColumnPrefix.accepts,Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,ok⟩
      have ht : head (some m) = some (some (i,j)) := by
        apply (head_pair_iff m lt).mpr
        intro r le
        have h := ok r (decide (r = i ∨ r = j)) (by rw [observedPair_bit,ite_eq_left le])
        exact h.trans decide_eq_true_iff
      refine ⟨ht,?_⟩
      intro r hk
      by_cases le : r ≤ j
      · have zero : trailing s r = false := by
          cases s with
          | none => rfl
          | some => simp [trailing,hs,not_lt.mpr le]
        rw [zero]
        simp [trailing,ht,not_lt.mpr le]
      · have h := ok r (trailing s r)
          (by rw [observedPair_bit,ite_eq_right le,ite_eq_left hk])
        apply Bool.eq_iff_iff.mpr
        simpa only [trailing,ht,decide_eq_true_eq,lt_of_not_ge le,true_and] using h
    · rintro ⟨ht,bits⟩
      refine ⟨m,rfl,?_⟩
      intro r bit seen
      rw [observedPair_bit] at seen
      split at seen
      next le =>
        rw [← Option.some.inj seen,decide_eq_true_eq]
        exact (head_pair_iff m lt).mp ht r le
      next le =>
        split at seen
        next hk =>
          rw [← Option.some.inj seen,← bits r hk]
          simp [trailing,ht,lt_of_not_ge le]
        next => contradiction

/-- Exact agreement for a prefix of any length, including one extending
past the last padded slot of this column. -/
theorem headPrefix_iff (s t : Symbol a) (k : ℕ) :
    (headPrefix s k).accepts t ↔
      (List.ofFn (letters t)).take k = (List.ofFn (letters s)).take k := by
  cases k with
  | zero => simp [headPrefix,ColumnPrefix.accepts]
  | succ k =>
    rw [take_letters_iff]
    cases s with
    | none =>
      cases t with
      | none => simp [headPrefix,ColumnPrefix.accepts]
      | some m =>
        by_cases large : 2 ≤ m.val.card <;> simp [headPrefix,ColumnPrefix.accepts,head,large]
    | some m =>
      by_cases large : 2 ≤ m.val.card
      · simp only [headPrefix,dite_eq_left large]
        exact observedPair_iff _ _ _ _ (by rw [head,dite_eq_left large])
      · cases t with
        | none => simp [headPrefix,ColumnPrefix.accepts,head,large]
        | some u =>
          by_cases pair : 2 ≤ u.val.card
          · have ne : u.val ≠ ∅ := fun h => by simp [h] at pair
            simp [headPrefix,ColumnPrefix.accepts,head,large,pair,ne]
          · have empty : u.val = ∅ := card_eq_zero.mp (by have := u.property; omega)
            simp [headPrefix,ColumnPrefix.accepts,head,large,trailing,empty]

end GraphCounting.Wilf.Insertion.Strip
