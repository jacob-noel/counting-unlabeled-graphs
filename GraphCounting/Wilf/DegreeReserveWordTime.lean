module

public import GraphCounting.Wilf.DegreeReserveWord
public import GraphCounting.Wilf.DegreeReserveReadTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Uniform bit cost of the word reservation

Both directions compute the dimensions and the number of middle
edges from the same prepared input. The word rank and the index in
the floor remain binary throughout.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Reflection.Machine Layout.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {x : X → Prepared}
  {r z : X → ℕ} {U : X → Board}

theorem packWord_time (hx : ComputableInPolyTime x src encPrepared)
    (hr : ComputableInPolyTime r src encNat) :
    ComputableInPolyTime (fun i => packWord (x i) (r i)) src (encProd encBoard encNat) := by
  have n := length_bits.comp hx.fst'
  have k := hx.snd'.fst'
  have d := hx.snd'.snd'
  have a := blockSize_poly n k
  have s := rows_poly n a k
  have T := unary_sub' (unary_sub' n (const 1)) s
  have m := unary_div' (unary_sum.comp (profile_time n s T k d)) (const 2)
  exact pack_time hx.fst' n s T a k d (Binomial.makeGraph_time T m hr)

theorem unpackWord_time (hx : ComputableInPolyTime x src encPrepared)
    (hU : ComputableInPolyTime U src encBoard) (hz : ComputableInPolyTime z src encNat) :
    ComputableInPolyTime (fun i => unpackWord (x i) (U i) (z i)) src (encProd encBool encNat) := by
  have n := length_bits.comp hx.fst'
  have k := hx.snd'.fst'
  have d := hx.snd'.snd'
  have a := blockSize_poly n k
  have s := rows_poly n a k
  have T := unary_sub' (unary_sub' n (const 1)) s
  have m := unary_div' (unary_sum.comp (profile_time n s T k d)) (const 2)
  exact extract_time T m (reservedWidth_time.comp hx) (unpack_time hx.fst' n s T a k d m hU hz)

end GraphCounting.Wilf.Degrees.Reserve.Machine
