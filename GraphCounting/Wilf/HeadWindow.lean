module

public import GraphCounting.Wilf.SweepHead
public import GraphCounting.Wilf.RowTools

/-! # A single-head transition as a three-symbol test

The scanned square alone can be written. A state at the next centre
must have arrived from a neighbour or stayed at the centre. At the
left wall a move to the left also stays in place.
-/

@[expose] public section

namespace GraphCounting.Wilf.HeadWindow

open Sweep Windows

abbrev Symbol (Q Γ : Type) := Option Q × Γ

variable {Q Γ : Type} {m : ℕ}

def row (c : Config Q Γ) (j : Fin m) : Symbol Q Γ :=
  (if j.val = c.head then some c.state else none, c.tape j.val)

def write (δ : Rule Q Γ) (s : Symbol Q Γ) : Γ :=
  match s.1 with
  | none => s.2
  | some q => (δ q s.2).1

def sends (δ : Rule Q Γ) (s : Symbol Q Γ) (q : Q) (move : Motion → Prop) : Prop :=
  ∃ r, s.1 = some r ∧ (δ r s.2).2.1 = q ∧ move (δ r s.2).2.2

def incoming (δ : Rule Q Γ) (w : Triple (Symbol Q Γ)) (q : Q) : Prop :=
  sends δ w.2.1 q (fun d => d = .stay ∨ (d = .left ∧ w.1 = none)) ∨
  (∃ s, w.1 = some s ∧ sends δ s q (· = .right)) ∨
  (∃ s, w.2.2 = some s ∧ sends δ s q (· = .left))

def stepTest (δ : Rule Q Γ) (w : Triple (Symbol Q Γ)) (s : Symbol Q Γ) : Prop :=
  s.2 = write δ w.2.1 ∧ ∀ q, s.1 = some q ↔ incoming δ w q

variable (δ : Rule Q Γ) (c : Config Q Γ)

theorem write_row (j : Fin m) :
    write δ (row c j) = (step δ c).tape j.val := by
  by_cases h : j.val = c.head
  · simp [write, row, step, h]
  · simp [write, row, step, h, Function.update_of_ne]

theorem sends_row (j : Fin m) (q : Q) (move : Motion → Prop) :
    sends δ (row c j) q move ↔ j.val = c.head ∧ (step δ c).state = q ∧
      move (δ c.state (c.tape c.head)).2.2 := by
  by_cases h : j.val = c.head <;> simp [sends, row, step, h]

/-- A state arrives at j precisely when the next head position is j. -/
theorem incoming_row (fit : c.head < m) (j : Fin m) (q : Q) :
    incoming δ (window (row c) j) q ↔ (row (step δ c) j).1 = some q := by
  have head : (step δ c).head = (δ c.state (c.tape c.head)).2.2.move c.head := rfl
  have atNext : (row (step δ c) j).1 = some q ↔
      j.val = (step δ c).head ∧ (step δ c).state = q := by
    by_cases h : j.val = (step δ c).head <;> simp [row, h]
  rw [atNext, head]
  let act := δ c.state (c.tape c.head)
  have left : (∃ a, (window (row c) j).1 = some a ∧ sends δ a q (· = .right)) ↔
      c.head + 1 = j.val ∧ (step δ c).state = q ∧ act.2.2 = .right := by
    by_cases h : j.val = 0
    · simp [window, h]
    simp [window, h, sends_row, act]
    grind
  have right : (∃ a, (window (row c) j).2.2 = some a ∧ sends δ a q (· = .left)) ↔
      j.val + 1 = c.head ∧ (step δ c).state = q ∧ act.2.2 = .left := by
    by_cases h : j.val + 1 = m
    · simp [window, h, fit.ne']
    simp [window, h, sends_row, act]
  have edge : (window (row c) j).1 = none ↔ j.val = 0 := by simp [window]
  have centre : (window (row c) j).2.1 = row c j := rfl
  rw [incoming, left, right, centre, sends_row]
  simp only [edge, act]
  cases d : (δ c.state (c.tape c.head)).2.2 <;> simp [Motion.move] <;> grind

/-- On a genuine row the local test forces exactly the next row. -/
theorem stepTest_iff (fit : c.head < m) (j : Fin m) (s : Symbol Q Γ) :
    stepTest δ (window (row c) j) s ↔ s = row (step δ c) j := by
  have centre : (window (row c) j).2.1 = row c j := rfl
  simp only [stepTest, centre, write_row, incoming_row δ c fit]
  constructor
  · rintro ⟨written, sent⟩
    refine Prod.ext ?_ written
    cases hs : s.1 <;> cases ht : (row (step δ c) j).1 <;>
      simp only [hs, ht] at sent <;> grind
  · rintro rfl
    exact ⟨rfl, fun _ => Iff.rfl⟩

end GraphCounting.Wilf.HeadWindow
