module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.DeriveFintype

/-! # A single head on a tape with a left boundary

One step reads the scanned symbol and the state, writes a single
symbol, and moves at most one position. The tape has no right wall.
-/

@[expose] public section

namespace GraphCounting.Wilf.Sweep

inductive Motion
  | left
  | right
  | stay
  deriving DecidableEq, Fintype

def Motion.move (d : Motion) (i : ℕ) : ℕ :=
  match d with
  | .left => i.pred
  | .right => i+1
  | .stay => i

abbrev Rule (Q Γ : Type) := Q → Γ → Γ × Q × Motion

@[ext] structure Config (Q Γ : Type) where
  state : Q
  head : ℕ
  tape : ℕ → Γ

variable {Q Γ : Type}

def step (δ : Rule Q Γ) (c : Config Q Γ) : Config Q Γ :=
  let a := δ c.state (c.tape c.head)
  ⟨a.2.1, a.2.2.move c.head, Function.update c.tape c.head a.1⟩

def run (δ : Rule Q Γ) (c : Config Q Γ) (t : ℕ) := (step δ)^[t] c

@[simp] theorem run_zero (δ : Rule Q Γ) (c : Config Q Γ) : run δ c 0 = c := rfl

theorem run_succ (δ : Rule Q Γ) (c : Config Q Γ) (t : ℕ) :
    run δ c (t+1) = step δ (run δ c t) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add (δ : Rule Q Γ) (c : Config Q Γ) (t u : ℕ) :
    run δ c (t+u) = run δ (run δ c t) u := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem run_head_le (δ : Rule Q Γ) (c : Config Q Γ) (t : ℕ) :
    (run δ c t).head ≤ c.head + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [run_succ]
    change Motion.move _ (run δ c t).head ≤ _
    have bound (d : Motion) : d.move (run δ c t).head ≤ c.head + (t+1) := by
      cases d <;> simp only [Motion.move, Nat.pred_eq_sub_one] <;> omega
    exact bound _

end GraphCounting.Wilf.Sweep
