module

public import GraphCounting.Wilf.DegreeReflectionMachine
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin

/-! # Algorithms for the injection and its inverse

The reverse scan uses just the saved degrees to reconstruct each move.
Capping degrees at n also controls every intermediate list when a
machine receives a malformed input.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reflection.Machine

open scoped Classical

variable {n : ℕ}

def excess (n : ℕ) (b d : List ℕ) := first n (fun i => b.getD i 0 < d.getD i 0)

def choose (n : ℕ) (b d : List ℕ) : Move :=
  let u := excess n b d
  let v := excess n d b
  (u,v,min (d.getD u 0 - b.getD u 0) (b.getD v 0 - d.getD v 0))

def changeDegree (d : List ℕ) (m : Move) (i : ℕ) :=
  if i = m.1 then d.getD i 0 - m.2.2 else
    if i = m.2.1 then d.getD i 0 + m.2.2 else d.getD i 0

def tick (n : ℕ) (b d : List ℕ) :=
  (List.range n).map fun i => min n (changeDegree d (choose n b d) i)

def applyStep (n : ℕ) (b : List ℕ) (B : Board) :=
  perform n false (choose n b (digits n B)) B

def send (n : ℕ) (b : List ℕ) (B : Board) :=
  (applyStep n b)^[n-1] B

def backStep (n : ℕ) (b d : List ℕ) (B : Board) (k : ℕ) :=
  perform n true (choose n b ((tick n b)^[k] d)) B

def restore (n : ℕ) (b d : List ℕ) (B : Board) :=
  (List.range (n-1)).reverse.foldl (backStep n b d) B

def accepts (n m : ℕ) (b d : List ℕ) (B : Board) :=
  let G := restore n b d B
  decide (digits n G = d) && decide (d.sum = 2*m) && decide (send n b G = B)

theorem value_ofFn (d : Profile n) (i : ℕ) : (List.ofFn d).getD i 0 = value d i := by
  by_cases hi : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_ofFn,value,dite_eq_left hi]
  · simp [List.getD_eq_getElem?_getD,value,hi]

theorem choose_eq (b d : Profile n) :
    choose n (List.ofFn b) (List.ofFn d) = move b d := by
  simp only [choose,excess,move,surplus,first,value_ofFn]

theorem send_eq (b : Profile n) (G : SimpleGraph (Fin n)) :
    send n (List.ofFn b) (board G) = board (forward b G) := by
  unfold send forward
  generalize n-1 = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (advance b),
      ih, applyStep, digits_eq, choose_eq, perform_eq]
    rfl

variable {b d : Profile n}

theorem next_bounded (mass : ∑ i, d i = ∑ i, b i)
    (hb : ∀ i, b i ≤ n) (hd : ∀ i, d i ≤ n) (i : Fin n) : next b d i ≤ n := by
  by_cases eq : d = b
  · rw [eq,next_idle]; exact hb i
  obtain ⟨u,v,c,eq,h⟩ := move_exists mass eq
  rw [next,eq,update]
  split
  · exact (Nat.sub_le _ _).trans (hd _)
  split
  next e =>
    have : i = v := Fin.ext e
    subst i
    have := hb v
    have := h.minus
    have := h.amount
    dsimp only
    omega
  next => exact hd _

theorem ticks_eq (mass : ∑ i, d i = ∑ i, b i) (hb : ∀ i, b i ≤ n)
    (hd : ∀ i, d i ≤ n) (k : ℕ) :
    (tick n (List.ofFn b))^[k] (List.ofFn d) = List.ofFn ((next b)^[k] d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply (next b)]
    have bound := next_bounded mass hb hd
    have head : tick n (List.ofFn b) (List.ofFn d) = List.ofFn (next b d) := by
      apply range_map
      intro i
      rw [choose_eq]
      simp only [changeDegree,value_ofFn,value_eq]
      exact min_eq_right (bound i)
    rw [head,ih (next_sum mass) bound]

theorem restore_eq (mass : ∑ i, d i = ∑ i, b i) (hb : ∀ i, b i ≤ n)
    (hd : ∀ i, d i ≤ n) (H : SimpleGraph (Fin n)) :
    restore n (List.ofFn b) (List.ofFn d) (board H) = board (recover b d H) := by
  unfold restore recover
  generalize n-1 = k
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,backStep,ticks_eq mass hb hd,choose_eq,perform_eq,ih,
      Function.iterate_succ_apply,retreat]
    simp only [Nat.add_sub_cancel]

theorem accepts_eq {m : ℕ} (balanced : Balanced b) (size : ∑ i, b i = 2*m)
    (hb : ∀ i, b i ≤ n) (p : Target b × (Fin n → Fin n)) :
    accepts n m (List.ofFn b) (List.ofFn fun i => (p.2 i).val) (board p.1.val) = true ↔
      p ∈ Set.range (store balanced size) := by
  rw [image]
  let f := fun i => (p.2 i).val
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.sum_ofFn]
  by_cases total : ∑ i, f i = 2*m
  · rw [restore_eq (total.trans size.symm) hb (fun i => (p.2 i).isLt.le),digits_eq,send_eq,
      List.ofFn_injective.eq_iff,board_injective.eq_iff]
    exact and_assoc
  · simp only [f] at total
    simp [total]

end GraphCounting.Wilf.Degrees.Reflection.Machine
