module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Foundations.Data.Nat.Doubling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The search limits in §§4.1 and 5

Index D, 2D, 4D, ... in reverse order. The greatest successful
index gives the first sufficient limit. Every limit is at most 2D².
-/

@[expose] public section

namespace GraphCounting.Wilf.PrimeSearch.Doubling

open Turing.MultiTapeTM ComputableInPolyTime

def endpoint (D i : ℕ) : ℕ := D * 2^(D.size-i)

theorem bounds (D i : ℕ) : D ≤ endpoint D i ∧ endpoint D i ≤ 2*D^2 := by
  refine ⟨Nat.le_mul_of_pos_right _ (by positivity), ?_⟩
  by_cases h : D = 0
  · simp [endpoint, h]
  have pos := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
  have power := Nat.lt_size.mp (by omega : D.size-1 < D.size)
  have upper : 2^D.size ≤ 2*D := by
    simpa only [← pow_succ', Nat.sub_add_cancel pos] using Nat.mul_le_mul_left 2 power
  calc
    _ ≤ D * (2*D) := Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans upper)
    _ = _ := by ring

variable {X : Type} {src : X ↪ List Bool} {d i : X → ℕ}

theorem endpoint_poly (hd : ComputableInPolyTime d src encUnary)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => endpoint (d x) (i x)) src encUnary := by
  apply unary_mul' hd
  have size := binary_size.comp (unary_to_binary.comp hd)
  apply binary_to_unary_bounded (binary_two_pow.comp (unary_sub' size hi))
    (unary_add' (unary_mul' (const 2) hd) (const 1))
  exact fun x => (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans (Nat.two_pow_size_le _)

end GraphCounting.Wilf.PrimeSearch.Doubling
