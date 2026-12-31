module

public import GraphCounting.Wilf.DegreePackedCount
public import GraphCounting.Wilf.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Binary cost of packing and extracting prefix counts

Only the lengths and exponents are unary. The base, the full product
and both moduli are binary integers.
-/

@[expose] public section

namespace GraphCounting.Wilf.Insertion.Strip

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n k : X → ℕ}

theorem packedBase_time (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => packedBase (n x)) src encNat := by
  simp only [packedBase,Nat.choose_two_right]
  have pairs := unary_div' (unary_mul' hn (unary_sub' hn (const 1))) (const 2)
  exact binary_pow' (const 2) (unary_add' pairs (const 2))

theorem unpackCount_time {w : X → ℕ} (hn : ComputableInPolyTime n src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hw : ComputableInPolyTime w src encNat) :
    ComputableInPolyTime (fun x => unpackCount (n x) (k x) (w x)) src encNat := by
  have z := packedBase_time hn
  have modulus := binary_pow' z (unary_add' (unary_mul' hn hk) (const 1))
  exact binary_mod' (binary_mod' hw modulus) (binary_sub' z (const 1))

theorem unpackCountInt_time {w : X → ℤ} (hn : ComputableInPolyTime n src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hw : ComputableInPolyTime w src encIntBin) :
    ComputableInPolyTime (fun x => unpackCount (n x) (k x) (w x).toNat) src encNat :=
  unpackCount_time hn hk (intBin_toNat.comp hw)

end GraphCounting.Wilf.Insertion.Strip
