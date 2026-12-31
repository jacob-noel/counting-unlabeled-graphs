module

public import GraphCounting.Wilf.SweepHead
public import CslibFrontier.Computability.Machines.Turing.SingleTape.CrossingSequence
import Mathlib.Tactic.DeriveFintype

/-! # Folding an integer-indexed tape at the origin

Cell i holds positions i and −i−1. The head state records which of
these two positions it scans. Crossing between −1 and 0 changes tracks
without changing the cell. The origin bit is never overwritten.
-/

@[expose] public section

namespace GraphCounting.Wilf.Sweep

namespace Fold

open Cslib.Turing SingleTapeTM

@[ext] structure Pair (Γ : Type) where
  first : Bool
  front : Option Γ
  back : Option Γ
  deriving Fintype

def back : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true

def index : ℤ → ℕ
  | .ofNat i => i
  | .negSucc i => i

variable {Γ : Type}

def tape (a : ℤ → Option Γ) (i : ℕ) : Pair Γ :=
  ⟨decide (i = 0), a (.ofNat i), a (.negSucc i)⟩

def Pair.read (cell : Pair Γ) (side : Bool) : Option Γ :=
  if side then cell.back else cell.front

def Pair.write (cell : Pair Γ) (side : Bool) (symbol : Option Γ) : Pair Γ :=
  if side then { cell with back := symbol } else { cell with front := symbol }

theorem read_tape (a : ℤ → Option Γ) (p : ℤ) :
    (tape a (index p)).read (back p) = a p := by cases p <;> rfl

theorem write_tape (a : ℤ → Option Γ) (p : ℤ) (symbol : Option Γ) :
    Function.update (tape a) (index p) ((tape a (index p)).write (back p) symbol) =
      tape (Function.update a p symbol) := by
  funext i
  cases p with
  | ofNat j | negSucc j =>
    by_cases h : i = j
    · subst i
      simp [index, tape, back, Pair.write]
      rfl
    · simp [index, tape, back, Pair.write, h]

/-- A move away from the fold goes right. A move towards it goes
left, except at cell zero where the tracks exchange roles. -/
def hop (side first : Bool) (d : Option Turing.Dir) : Bool × Motion :=
  match d with
  | none => (side, .stay)
  | some .left =>
    if side then (true, .right) else if first then (true, .stay) else (false, .left)
  | some .right =>
    if !side then (false, .right) else if first then (false, .stay) else (true, .left)

theorem hop_correct (p : ℤ) (d : Option Turing.Dir) :
    let h := hop (back p) (decide (index p = 0)) d
    h.1 = back (p + moveShift d) ∧ h.2.move (index p) = index (p + moveShift d) := by
  rcases p with (_|n) | (_|n) <;> rcases d with _ | _ | _ <;> try exact ⟨rfl, rfl⟩
  rw [show Int.ofNat (n+1) + moveShift (some Turing.Dir.left) = Int.ofNat n by
    change ((n+1 : ℕ) : ℤ) + -1 = (n : ℤ)
    omega]
  exact ⟨rfl, rfl⟩

end Fold

end GraphCounting.Wilf.Sweep
