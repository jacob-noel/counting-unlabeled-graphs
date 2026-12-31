module

public import GraphCounting.Wilf.LocalDivisionFields
public import GraphCounting.Wilf.LocalDivisionFloor
public import GraphCounting.Wilf.Membership.BudgetRoom
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.Linarith

/-! # Fitting the signed copies into the identity term

The stage, depth and copy index use three fields. The type occupies n
fields and the tuple n+1. Every field is bounded by the larger alphabet.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted

open Turing.MultiTapeTM ComputableInPolyTime

def fieldCount (n : ℕ) := 2*n+4
def base (n h : ℕ) := max h (n+1)
def budget (n h : ℕ) := Fields.width (fieldCount n) (base n h)

variable {n h : ℕ}

/-- The upper endpoint from the choice of the prime in §9.3. -/
theorem grid_bound (hn : 0 < n) (hh : h ≤ 2*(2*n.choose 2+2*n)) :
    base n h ≤ 4*n*n := by
  rw [Nat.two_mul_choose_two] at hh
  change max _ _ ≤ _
  have pair : n*(n-1) + n = n*n := by
    rw [← Nat.mul_succ, show (n-1).succ = n by omega]
  exact max_le (by nlinarith [Nat.le_mul_self n])
    (by nlinarith [Nat.le_mul_self n])

/-- The explicit O(n log n) code size in §10.3. -/
theorem budget_bound (hn : 0 < n) (hh : h ≤ 2*(2*n.choose 2+2*n)) :
    budget n h ≤ 18*n*(n.size+1) := by
  have bits := (Nat.size_le_size (grid_bound hn hh)).trans (Nat.size_mul_le (4*n) n)
  have baseSize : Nat.size 4 = 3 := by decide
  have field : (base n h).size ≤ 3*(n.size+1) := by
    have := Nat.size_mul_le 4 n
    omega
  have count : fieldCount n ≤ 6*n := by unfold fieldCount; omega
  exact (Nat.mul_le_mul count field).trans (by nlinarith)

/-- The first positions at the identity suffice for all large orders. -/
theorem identity_room (hn : 2^16 ≤ n) (hh : h ≤ 2*(2*n.choose 2+2*n)) :
    2^(budget n h) ≤ Membership.A (Floor.identityShape n).val := by
  change _ ≤ Membership.A (Multiset.replicate n 1)
  rw [Membership.A_identity, Nat.le_div_iff_mul_le (Nat.factorial_pos n)]
  refine (Nat.mul_le_mul_left _ (Membership.factorial_le_binary n)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have fits := Membership.length_fits (C := 40) (k := 16) (by decide) hn
  have pairs : 2 * n.choose 2 + n = n*n := by
    rw [Nat.two_mul_choose_two, ← Nat.mul_succ, show (n-1).succ = n by omega]
  have count := budget_bound (by omega : 0 < n) hh
  nlinarith [Nat.mul_le_mul_left n fits]

variable {X : Type} {src : X ↪ List Bool} {N H : X → ℕ}

theorem fieldCount_poly (hn : ComputableInPolyTime N src encUnary) :
    ComputableInPolyTime (fun x => fieldCount (N x)) src encUnary :=
  unary_add' (unary_mul' (const 2) hn) (const 4)

theorem base_poly (hn : ComputableInPolyTime N src encUnary)
    (hh : ComputableInPolyTime H src encUnary) :
    ComputableInPolyTime (fun x => base (N x) (H x)) src encUnary :=
  unary_max.comp (hh.prod (unary_add' hn (const 1)))

theorem budget_poly (hn : ComputableInPolyTime N src encUnary)
    (hh : ComputableInPolyTime H src encUnary) :
    ComputableInPolyTime (fun x => budget (N x) (H x)) src encUnary :=
  Fields.width_poly (fieldCount_poly hn) (base_poly hn hh)

end GraphCounting.Wilf.LocalDivision.Unrestricted
