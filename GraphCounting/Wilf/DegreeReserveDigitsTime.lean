module

public import GraphCounting.Wilf.DegreeReserveDigits
public import GraphCounting.Wilf.DegreeReflectionTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Bit cost of the degree word

Only the ordered digits and dimensions are unary. The place values,
their sum, and the quotient and remainder calculations all use binary
arithmetic.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n T z : X → ℕ} {G : X → Board}

theorem degreeCode_time (hn : ComputableInPolyTime n src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => degreeCode (n x) (T x) (G x)) src encNat := by
  apply binary_sum.comp
  apply mapWithInput (range.comp hT)
  have p := fst src encUnary
  have i := snd src encUnary
  have row := listGetDWithInput ((digits_time hT hG).comp p) i 0
  exact binary_mul' (unary_to_binary.comp row)
    (binary_pow' (unary_to_binary.comp (hn.comp p)) i)

theorem degreeWord_time (hn : ComputableInPolyTime n src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (hz : ComputableInPolyTime z src encNat) :
    ComputableInPolyTime (fun x => degreeWord (n x) (T x) (z x)) src (encList encUnary) := by
  have base := unary_to_binary.comp hn
  have low := binary_mod' hz (binary_pow' base hT)
  have bound := unary_max.comp (hn.prod (const 1))
  apply mapWithInput (range.comp hT)
  have p := fst src encUnary
  have place := binary_pow' (base.comp p) (snd src encUnary)
  have digit := binary_mod' (binary_div' (low.comp p) place)
    (unary_to_binary.comp (bound.comp p))
  apply binary_to_unary_bounded digit (bound.comp p)
  exact fun _ => (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ 1))).le

end GraphCounting.Wilf.Degrees.Reserve.Machine
