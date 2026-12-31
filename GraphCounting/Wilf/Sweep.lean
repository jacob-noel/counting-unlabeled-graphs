module

public import GraphCounting.Wilf.SweepRun
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Correct

/-! # The single-head verifier of §6.4

CSLib Frontier simulates the multitape verifier by bounded sweeps on an
integer-indexed tape. Folding that tape costs no extra time per step,
and one final read makes each answer absorbing. The alphabet and state
set depend only on the original machine.
-/

@[expose] public section

namespace GraphCounting.Wilf.Sweep

open Turing

noncomputable section

abbrev Symbol (k : ℕ) := Bool ⊕ MultiTapeTM.ToSingleTape.Cell k Bool
abbrev Cell (k : ℕ) := Fold.Pair (Symbol k)

def initialCell (k : ℕ) (first : Bool) (bit : Option Bool) : Cell k :=
  ⟨first, bit.map Sum.inl, none⟩

theorem initialCell_injective (k : ℕ) (first : Bool) :
    Function.Injective (initialCell k first) := by
  intro x y h
  cases x <;> cases y <;> simp_all [initialCell]

@[simp] theorem initialCell_inj {k : ℕ} {first : Bool} {a b : Option Bool} :
    initialCell k first a = initialCell k first b ↔ a = b :=
  (initialCell_injective k first).eq_iff

variable {k : ℕ} {Q : Type} [Fintype Q] (tm : MultiTapeTM k Bool Q)

abbrev State (tm : MultiTapeTM k Bool Q) := Fold.Control tm.toSingleTape

def initialState : State tm := .inl (some tm.toSingleTape.q₀, false)

def verdict (b : Bool) : State tm := .inr b

theorem verdict_injective : Function.Injective (verdict tm) := Sum.inr_injective

@[simp] theorem verdict_inj {a b : Bool} : verdict tm a = verdict tm b ↔ a = b :=
  (verdict_injective tm).eq_iff

def answer : Option (Symbol k) → Bool
  | some (.inl b) => b
  | _ => false

def rule : Rule (State tm) (Cell k) := Fold.transition tm.toSingleTape answer

@[simp] theorem rule_verdict (b : Bool) (cell : Cell k) :
    rule tm (verdict tm b) cell = (cell, verdict tm b, .stay) := rfl

private theorem initial_eq (x : List Bool) :
    Fold.encode tm.toSingleTape (tm.toSingleTape.absInit (x.map Sum.inl)) =
      ⟨initialState tm, 0, fun i => initialCell k (decide (i = 0)) x[i]?⟩ := by
  refine Config.ext rfl rfl ?_
  funext i
  change Fold.tape (Cslib.Turing.BiTape.mk₁ (x.map Sum.inl)).read i = _
  simp [Fold.tape, initialCell, Cslib.Turing.BiTape.read_mk₁]

/-- An exact upper bound for the sweeps and final read. In every
later row the head remains in the same verdict state. -/
theorem simulation {x : List Bool} {b : Bool} {t s N : ℕ}
    (h : tm.ComputesInTimeAndSpace x [b] t s)
    (ht : 4 * (2*k+10)^2 * (t+1) * (x.length+t+1) + 1 ≤ N) :
    (run (rule tm) ⟨initialState tm, 0, fun i => initialCell k (decide (i = 0)) x[i]?⟩ N).state =
      verdict tm b := by
  rw [← initial_eq]
  exact Fold.simulation tm.toSingleTape answer
    (tm.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace h) ht

end

end GraphCounting.Wilf.Sweep
