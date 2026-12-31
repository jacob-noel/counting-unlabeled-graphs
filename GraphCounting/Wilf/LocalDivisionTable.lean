module

public import GraphCounting.Wilf.LocalDivisionCodec
public import GraphCounting.Wilf.LocalDivisionTypes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-! # Bit complexity of the cycle recurrence

At stage t the machine has entries 0 through t−1. Every lookup uses a
strictly earlier index. All entries, including the accumulator for the
current sum, are words of polynomial length.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Types

open Turing.MultiTapeTM
open ComputableInPolyTime hiding courseOfValues courseOfValuesVal
open Cslib.ForMathlib.List (courseOfValues courseOfValuesVal length_courseOfValues
  getD_courseOfValues)

variable {X K Y : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] (C : Codec src A dst) [Inhabited K]

def step (x : X) (H : ℕ → K) (j : ℕ) (l : List K) :=
  if l.length = 0 then C.nat x 1 else
    C.sum x ((List.range (l.length+1)).map fun r =>
      if j < r then C.mul x (C.mul x (C.nat x (companions l.length r)) (H r))
        (l.getD (l.length-r) default)
      else C.nat x 0)

def lookup (x : X) (H : ℕ → K) (j t : ℕ) := courseOfValuesVal (step C x H j) t

/-- A color weight is needed only at a positive length within the current size. -/
theorem lookup_eq {x : X} {H : ℕ → K} {f : ℕ → A x} (j t : ℕ)
    (h : ∀ r, j < r → r ≤ t → H r = C.encode x (f r)) :
    lookup C x H j t = C.encode x (U f j t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [lookup, courseOfValuesVal, step, length_courseOfValues]
    split
    next ht => rw [ht, U_zero, C.nat_eq, Nat.cast_one]
    next ht =>
      let term := fun r => if j < r then (companions t r : A x) * f r * U f j (t-r) else 0
      have total : U f j t = ((List.range (t+1)).map term).sum := by
        have support : Finset.Ioc j t = (Finset.range (t+1)).filter fun r => j < r := by
          ext r
          rw [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]
          omega
        rw [U_step f j (Nat.pos_of_ne_zero ht), support, Finset.sum_filter,
          ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
      rw [total, ← C.sum_eq, List.map_map]
      apply congrArg (C.sum x)
      apply List.map_congr_left
      intro r hr
      have le := Nat.le_of_lt_succ (List.mem_range.mp hr)
      simp only [term, Function.comp_apply]
      split
      next lt =>
        have before : t-r < t := by omega
        rw [getD_courseOfValues _ _ before, ← lookup, ih _ before (fun k hk hkt =>
          h k hk (hkt.trans (Nat.sub_le _ _))), C.nat_eq, h r lt le, C.mul_eq, C.mul_eq]
      next => rw [C.nat_eq, Nat.cast_zero]

variable {input : Y ↪ List Bool} {x : Y → X} {j t : Y → ℕ}
  {H : Y → ℕ → K} {l : Y → List K}

private theorem step_poly (hx : ComputableInPolyTime x input src)
    (hH : ComputableInPolyTime (fun p => H p.1 p.2) (encProd input encUnary) dst)
    (hj : ComputableInPolyTime j input encUnary)
    (hl : ComputableInPolyTime l input (encList dst)) :
    ComputableInPolyTime (fun y => step C (x y) (H y) (j y) (l y)) input dst := by
  have len := hl.length_list'
  unfold step
  apply ite_decide (unary_beq len (const 0)) (C.nat_poly hx (const 1))
  apply C.sum_poly hx
  apply mapWithInput (range.comp (unary_add' len (const 1)))
  have par := fst input encUnary
  have r := snd input encUnary
  have m := len.comp par
  have index := unary_sub' m r
  have coeff := binary_div' (binary_factorial.comp (unary_sub' m (const 1)))
    (binary_factorial.comp index)
  have p := hx.comp par
  exact ite_decide (unary_lt' (hj.comp par) r)
    (C.mul_poly p (C.mul_poly p (C.nat_poly p coeff) hH)
      (listGetDWithInput (hl.comp par) index default))
    (C.nat_poly p (const 0))

theorem lookup_poly (hx : ComputableInPolyTime x input src)
    (hH : ComputableInPolyTime (fun p => H p.1 p.2) (encProd input encUnary) dst)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun y => lookup C (x y) (H y) (j y) (t y)) input dst := by
  apply step_poly C hx hH hj
  have par := fst input (encList dst)
  have coeff := hH.comp (((fst (encProd input (encList dst)) encUnary).fst').prod (snd _ encUnary))
  apply courseOfValuesWithInput (step := fun y => step C (x y) (H y) (j y)) ht
    (step_poly C (hx.comp par) coeff (hj.comp par) (snd input (encList dst)))
    (C.width_time.comp hx).polyBounded
  intro y i _
  rw [courseOfValuesVal, step]
  split
  · rw [C.nat_eq]
    exact C.fits _ _
  · exact C.reduce_bound C.add 0 _ _

end GraphCounting.Wilf.LocalDivision.Types
