module

public import GraphCounting.Wilf.SweepFold
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-! # Simulating the absolute run with one head

Each step of the two-sided machine takes one step on the folded tape.
Once that machine halts, one final step inspects the answer under the
head and enters the corresponding absorbing state.
-/

@[expose] public section

namespace GraphCounting.Wilf.Sweep

namespace Fold

open Cslib.Turing SingleTapeTM

variable {Γ : Type} [Inhabited Γ] [Fintype Γ]

/-- The left summand contains the source control and the current
track. The right summand contains the final answer. -/
abbrev Control (tm : SingleTapeTM Γ) := (Option tm.State × Bool) ⊕ Bool

variable (tm : SingleTapeTM Γ) (answer : Option Γ → Bool)

def transition : Rule (Control tm) (Pair Γ)
  | .inr b, cell => (cell, .inr b, .stay)
  | .inl (none, side), cell => (cell, .inr (answer (cell.read side)), .stay)
  | .inl (some q, side), cell =>
    let a := tm.tr q (cell.read side)
    let h := hop side cell.first a.1.movement
    (cell.write side a.1.symbol, .inl (a.2, h.1), h.2)

def encode (c : tm.AbsCfg) : Config (Control tm) (Pair Γ) :=
  ⟨.inl (c.state, back c.pos), index c.pos, tape c.cells⟩

def result (c : tm.AbsCfg) : Config (Control tm) (Pair Γ) :=
  { encode tm c with state := .inr (answer c.scanned) }

private theorem active_step {c : tm.AbsCfg} {q : tm.State} (h : c.state = some q) :
    step (transition tm answer) (encode tm c) = encode tm c.next := by
  have hop' := hop_correct c.pos (tm.tr q (c.cells c.pos)).1.movement
  simp only [step, encode, AbsCfg.next, h, transition, read_tape, write_tape]
  exact Config.ext (congrArg (fun side => Sum.inl ((tm.tr q (c.cells c.pos)).2, side)) hop'.1)
    hop'.2 rfl

private theorem read_step {c : tm.AbsCfg} (h : c.state = none) :
    step (transition tm answer) (encode tm c) = result tm answer c := by
  simp [step, result, encode, h, transition, read_tape, AbsCfg.scanned, Motion.move]

private theorem fixed_step (c : tm.AbsCfg) :
    step (transition tm answer) (result tm answer c) = result tm answer c := by
  simp [step, result, transition, Motion.move]

/-- There can be slack between halting and the reported time bound.
The simulated configuration either agrees with the source or has
already read the answer. -/
private theorem simulation_cases (c : tm.AbsCfg) (t : ℕ) :
    let a := c.run t
    let b := run (transition tm answer) (encode tm c) t
    b = encode tm a ∨ (a.state = none ∧ b = result tm answer a) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    have next : c.run (t+1) = (c.run t).next := Function.iterate_succ_apply' _ _ _
    dsimp only at ih ⊢
    rw [run_succ, next]
    rcases ih with h | ⟨hs, h⟩
    · rw [h]
      cases hs : (c.run t).state with
      | none =>
        rw [AbsCfg.next_of_none hs]
        exact Or.inr ⟨hs, read_step tm answer hs⟩
      | some q => exact Or.inl (active_step tm answer hs)
    · rw [AbsCfg.next_of_none hs, h]
      exact Or.inr ⟨hs, fixed_step tm answer _⟩

theorem simulation {x y : List Γ} {t N : ℕ} (h : tm.OutputsWithinTime x y t)
    (ht : t+1 ≤ N) :
    (run (transition tm answer) (encode tm (tm.absInit x)) N).state =
      Sum.inr (answer y.head?) := by
  obtain ⟨halt, out⟩ := absRun_of_outputsWithinTime h
  have read : run (transition tm answer) (encode tm (tm.absInit x)) (t+1) =
      result tm answer ((tm.absInit x).run t) := by
    rw [run_succ]
    rcases simulation_cases tm answer (tm.absInit x) t with ready | ⟨_, done⟩
    · rw [ready, read_step tm answer halt]
    · rw [done, fixed_step]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [run_add, read, run, Function.iterate_fixed (fixed_step tm answer _) u]
  exact congrArg (fun a => Sum.inr (answer a)) out

end Fold

end GraphCounting.Wilf.Sweep
