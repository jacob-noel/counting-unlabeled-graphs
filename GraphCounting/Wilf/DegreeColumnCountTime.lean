module

public import GraphCounting.Wilf.DegreeColumnCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! # Polynomial bit time for the column factor

Row and letter indices are unary. The argument of the cost polynomial
and the products of row weights are binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool}
    {a t z r : X → ℕ} {mixed mark : X → Bool} {u : X → List ℕ}

theorem mergedMasks_time (ha : ComputableInPolyTime a src encUnary)
    (ht : ComputableInPolyTime t src encNat) :
    ComputableInPolyTime (fun x => mergedMasks (a x) (t x)) src encNat :=
  binary_sub' (binary_pow' (binary_add' (const 1) ht) ha)
    (binary_mul' (unary_to_binary.comp (unary_sub' ha (const 1))) ht)

/-- Evaluate a function of the current observation. The free suffix
and a known row take different branches. -/
theorem pairState_apply_time {Y : Type} {dst : Y ↪ List Bool} {f : X → Option Bool → Y}
    (ha : ComputableInPolyTime a src encUnary)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary)
    (free : ComputableInPolyTime (fun x => f x none) src dst)
    (fixed : ComputableInPolyTime (fun x => f x.1 (some x.2)) (encProd src encBool) dst) :
    ComputableInPolyTime (fun x => f x (pairState (a x) (u x) (r x))) src dst := by
  have p := unary_sub' (listGetDWithInput hu (const 0) 0) (const 4)
  have i := unary_div' p ha
  have j := unary_mod' p ha
  have head := decide_or (unary_beq hr i) (unary_beq hr j)
  have slot := unary_add' hr (const 1)
  have bit := decide_eq' (listGetDWithInput hu slot 0) (const 1)
  simp only [pairState,apply_ite (f _)]
  exact ite_decide (unary_le' hr j) (fixed.comp (id'.prod head))
    (ite_decide (unary_lt' slot hu.length_list') (fixed.comp (id'.prod bit)) free)

theorem markWeight_time (hm : ComputableInPolyTime mixed src encBool)
    (hz : ComputableInPolyTime z src encNat) (hb : ComputableInPolyTime mark src encBool) :
    ComputableInPolyTime (fun x => markWeight (mixed x) (z x) (mark x)) src encNat :=
  hm.ite hz (hb.ite (binary_pow' hz (const 2)) (const 1))

theorem pairCount_time (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime mixed src encBool) (hz : ComputableInPolyTime z src encNat)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => pairCount (a x) (mixed x) (z x) (u x)) src encNat := by
  apply binary_prod.comp
  apply mapWithInput (range.comp ha)
  have p := fst src encUnary
  refine pairState_apply_time (f := fun x => rowFactor (mixed x.1) (z x.1))
    (ha.comp p) (hu.comp p) (snd src encUnary) ?_ ?_
  · exact binary_add' ((markWeight_time hm hz (const false)).comp p)
      ((markWeight_time hm hz (const true)).comp p)
  have q := fst (encProd src encUnary) encBool
  exact markWeight_time (hm.comp q.fst') (hz.comp q.fst') (snd _ encBool)

theorem columnFactor_time (ha : ComputableInPolyTime a src encUnary)
    (hm : ComputableInPolyTime mixed src encBool) (hz : ComputableInPolyTime z src encNat)
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => columnFactor (a x) (mixed x) (z x) (u x)) src encNat := by
  have square := binary_pow' hz (const 2)
  have power := binary_pow' hz ha
  have first := listGetDWithInput hu (const 0) 0
  have untouched := hm.ite (binary_mul' (mergedMasks_time ha (const 1)) power)
    (mergedMasks_time ha square)
  exact ite_decide (decide_eq' hu.length_list' (const 0)) untouched
    (ite_decide (decide_eq' first (const 2)) (hm.ite power (const 1))
      (ite_decide (decide_eq' first (const 3)) (hm.ite power square)
        (pairCount_time ha hm hz hu)))

end GraphCounting.Wilf.Degrees.Reserve.Machine
