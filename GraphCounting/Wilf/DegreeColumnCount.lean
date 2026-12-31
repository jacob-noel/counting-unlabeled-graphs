module

public import GraphCounting.Wilf.DegreeColumnLetters
public import GraphCounting.Wilf.DegreeHeadPrefix
public import GraphCounting.Wilf.InsertionStripFactors

/-! # Counting completions of one numeric column prefix

An untouched column uses the merged singleton polynomial of §11.4.
Once a pair is known, each decided row contributes one weight and
each undecided row contributes the sum of two weights. These are
integer evaluations at the full-cost variable.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip

def mergedMasks (a t : ℕ) : ℕ := (1+t)^a - (a-1)*t

/-- For a pair head, the first two marks determine every slot through
the second mark. Later rows read their own padded bit if present. -/
def pairState (a : ℕ) (u : List ℕ) (r : ℕ) : Option Bool :=
  let p := u.getD 0 0 - 4
  let i := p / a
  let j := p % a
  if r ≤ j then some (decide (r = i ∨ r = j))
  else if r+1 < u.length then some (decide (u.getD (r+1) 0 = 1)) else none

def markWeight (mixed : Bool) (z : ℕ) (mark : Bool) : ℕ :=
  if mixed then z else if mark then z^2 else 1

def rowFactor (mixed : Bool) (z : ℕ) : Option Bool → ℕ
  | some b => markWeight mixed z b
  | none => markWeight mixed z false + markWeight mixed z true

def pairCount (a : ℕ) (mixed : Bool) (z : ℕ) (u : List ℕ) : ℕ :=
  ((List.range a).map fun r => rowFactor mixed z (pairState a u r)).prod

def columnFactor (a : ℕ) (mixed : Bool) (z : ℕ) (u : List ℕ) : ℕ :=
  if u.length = 0 then
    if mixed then mergedMasks a 1 * z^a else mergedMasks a (z^2)
  else if u.getD 0 0 = 2 then
    if mixed then z^a else 1
  else if u.getD 0 0 = 3 then
    if mixed then z^a else z^2
  else pairCount a mixed z u

section Correctness

open scoped Classical

variable {a n : ℕ} {σ : Equiv.Perm (Fin n)} {side : Cycles σ → Bool}

/-- The subtraction in the natural-number program is exact. -/
theorem mergedMasks_eq (a t : ℕ) :
    (mergedMasks a t : ℤ) = Insertion.Strip.Z a (t : ℤ) := by
  have linear : 1 + a*t ≤ (1+t)^a := by
    exact_mod_cast one_add_mul_le_pow (a := (t : ℤ)) (by omega) a
  have bound : (a-1)*t ≤ (1+t)^a :=
    (Nat.mul_le_mul_right t (Nat.sub_le a 1)).trans ((Nat.le_add_left _ _).trans linear)
  rw [mergedMasks,Nat.cast_sub bound,Insertion.Strip.Z]
  push_cast
  rfl

noncomputable def columnDigits (s : Symbol a) : List ℕ :=
  (List.ofFn (Insertion.Strip.letters s)).map letterCode

theorem columnDigits_eq (s : Symbol a) :
    columnDigits s = letterCode (.inl (head s)) ::
      List.ofFn (fun r => if trailing s r then 1 else 0) := by
  rw [columnDigits,List.ofFn_succ,List.map_cons,List.map_ofFn]
  simp only [Function.comp_def,Insertion.Strip.letters,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem pairState_eq (s : Symbol a) (k : ℕ) {i j : Fin a} (lt : i < j)
    (hs : head s = some (some (i,j))) (r : Fin a) :
    pairState a ((columnDigits s).take (k+1)) r.val = (observedPair s k lt).bit r := by
  have pos := Nat.zero_lt_of_lt j.isLt
  rw [observedPair_bit,columnDigits_eq,hs,List.take_succ_cons]
  simp only [pairState,List.getD_cons_zero,letterCode,Nat.add_sub_cancel_left,
    Nat.mul_comm i.val,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,← Fin.le_def,Fin.val_inj]
  split
  · rfl
  · simp only [List.length_cons,Nat.succ_lt_succ_iff,List.length_take,List.length_ofFn,
      lt_min_iff,r.isLt,and_true]
    split
    next h =>
      rw [List.getD_cons_succ,List.getD_eq_getElem _ _ (by simp [h]),
        List.getElem_take,List.getElem_ofFn]
      cases ht : trailing s r <;> rfl
    next => rfl

private theorem rowFactor_eq (b c : Bool) (z : ℕ) (x : Option Bool) :
    (rowFactor (decide (b ≠ c)) z x : ℤ) =
      factor (fun e => ∀ t, x = some t → ((e ↔ b = false) ↔ t = true))
        (fun e => (z : ℤ) ^ (endCost e b + endCost e c)) := by
  cases b <;> cases c <;> rcases x with _ | (_|_) <;>
    simp [factor,endCost,rowFactor,markWeight,add_comm]

private theorem pairCount_eq (v : AllColumns side a) (s : Symbol a) (k : ℕ)
    {i j : Fin a} (lt : i < j) (hs : head s = some (some (i,j))) (row : Fin a) (z : ℕ) :
    (pairCount a (decide (v.1.1 ≠ side (col v.1 v.2))) z ((columnDigits s).take (k+1)) : ℤ) =
      countColumn row v.1.1 (.pair (observedPair s k lt))
        (fun r e => (z : ℤ)^orbitCost side (cellOrbit (v,r)) e) := by
  rw [pairCount,← List.prod_toFinset _ List.nodup_range,List.toFinset_range,
    ← Fin.prod_univ_eq_prod_range,Nat.cast_prod]
  simp only [countColumn,columnValue,ColumnPrefix.accepts,reduceCtorEq,false_and,exists_false,
    ite_false,sum_const_zero,sub_zero,cell_cost]
  refine prod_congr rfl fun r _ => ?_
  rw [pairState_eq s k lt hs]
  exact rowFactor_eq _ _ _ _

private theorem emptyCount_eq (v : AllColumns side a) (j : Fin a) (z : ℕ) :
    ((if v.1.1 ≠ side (col v.1 v.2) then z^a else 1 : ℕ) : ℤ) =
      countColumn j v.1.1 .empty (fun r e => (z : ℤ)^orbitCost side (cellOrbit (v,r)) e) := by
  simp only [countColumn,columnValue,ColumnPrefix.accepts,cell_cost,factor,endCost]
  cases v.1.1 <;> cases side (col v.1 v.2) <;> simp

private theorem starCount_eq (v : AllColumns side a) (j : Fin a) (z : ℕ) :
    ((if v.1.1 ≠ side (col v.1 v.2) then z^a else z^2 : ℕ) : ℤ) =
      countColumn j v.1.1 .star (fun r e => (z : ℤ)^orbitCost side (cellOrbit (v,r)) e) := by
  simp only [countColumn,columnValue,ColumnPrefix.accepts,ite_true,filter_ne',
    sum_erase_eq_sub (mem_univ j),sub_sub_cancel]
  have row (r : Fin a) :
      (z : ℤ)^orbitCost side (cellOrbit (v,r)) (single v.1.1 j r) =
        if v.1.1 ≠ side (col v.1 v.2) then (z : ℤ) else if r = j then (z : ℤ)^2 else 1 := by
    rw [cell_cost]
    cases v.1.1 <;> cases side (col v.1 v.2) <;> by_cases e : r = j <;>
      simp [single,endCost,e]
  simp_rw [row]
  split <;> simp_all [prod_ite_eq']

theorem columnFactor_eq (v : AllColumns side a) (s : Symbol a) (k : ℕ) (j : Fin a) (z : ℕ) :
    (columnFactor a (decide (v.1.1 ≠ side (col v.1 v.2))) z
      (((List.ofFn (Insertion.Strip.letters s)).map letterCode).take k) : ℤ) =
      countColumn j v.1.1 (headPrefix s k)
        (fun i e => (z : ℤ)^orbitCost side (cellOrbit (v,i)) e) := by
  rw [← columnDigits]
  cases k with
  | zero =>
    rw [headPrefix,count_column_free,List.take_zero]
    by_cases same : v.1.1 = side (col v.1 v.2) <;>
      simp [columnFactor,colFactor,same,mergedMasks_eq]
  | succ k =>
    cases s with
    | none =>
      simpa [columnFactor,columnDigits_eq,headPrefix,head,letterCode] using starCount_eq v j z
    | some m =>
      by_cases large : 2 ≤ m.val.card
      · have eq : head (some m) = some (some ((firstPair m.val large).choose,
            (firstPair m.val large).choose_spec.choose)) := by rw [head,dite_eq_left large]
        have two (x : ℕ) : 4+x ≠ 2 := by omega
        have three (x : ℕ) : 4+x ≠ 3 := by omega
        simpa [columnFactor,columnDigits_eq,headPrefix,large,eq,letterCode,two,three] using
          pairCount_eq v (some m) k (firstPair m.val large).choose_spec.choose_spec.1 eq j z
      · simpa [columnFactor,columnDigits_eq,headPrefix,head,large,letterCode] using
          emptyCount_eq v j z

end Correctness

end GraphCounting.Wilf.Degrees.Reserve.Machine
