module

public import GraphCounting.Wilf.DegreeLayoutFloor
public import GraphCounting.Wilf.DegreeLayoutMachine
public import GraphCounting.Wilf.DegreeReflectionUniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Uniform time for the prescribed strips

All loop lengths and all quantities used in cyclic tests are unary.
The adjacency matrices on both sides use the same format as the
reflection algorithm.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Layout.Machine

open Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n s T k d i j : X → ℕ} {H : X → Board}

theorem delta_time (hn : ComputableInPolyTime n src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => delta (n x) (d x)) src encUnary :=
  ite_decide (unary_lt' (unary_div' (unary_sub' hn (const 1)) (const 2)) hd)
    (const 1) (const 0)

theorem q_time (hn : ComputableInPolyTime n src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => q (n x) (k x) (d x)) src encUnary :=
  unary_sub' hk (delta_time hn hd)

theorem e_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => e (n x) (s x) (d x)) src encUnary :=
  unary_sub' hd (unary_mul' hs (delta_time hn hd))

theorem used_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => used (n x) (s x) (k x) (d x)) src encUnary :=
  unary_add' (unary_mul' hs (q_time hn hk hd)) (e_time hn hs hd)

theorem profile_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hT : ComputableInPolyTime T src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => profile (n x) (s x) (T x) (k x) (d x)) src
      (encList encUnary) := by
  have m := used_time hn hs hk hd
  apply mapWithInput (range.comp hT)
  have p := fst src encUnary
  exact unary_sub' (hk.comp p) (unary_add' ((unary_div' m hT).comp p)
    (ite_decide (unary_lt' (snd src encUnary) ((unary_mod' m hT).comp p)) (const 1) (const 0)))

theorem mark_time (hT : ComputableInPolyTime T src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => mark (T x) (i x) (k x) (j x)) src encBool := by
  apply anyWithInput (range.comp hk)
  have p := fst src encUnary
  exact unary_beq (unary_mod' (unary_add' (hi.comp p) (snd src encUnary)) (hT.comp p)) (hj.comp p)

theorem startBit_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hT : ComputableInPolyTime T src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => startBit (n x) (s x) (T x) (k x) (d x) (i x) (j x))
      src encBool := by
  have q := q_time hn hk hd
  have last := unary_sub' hn (const 1)
  exact ite_decide (unary_beq hj last) (unary_lt' (unary_div' last (const 2)) hd)
    (mark_time hT (unary_mul' hi q) q (unary_sub' hj hs))

theorem bit_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hT : ComputableInPolyTime T src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hH : ComputableInPolyTime H src encBoard)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => bit (n x) (s x) (T x) (k x) (d x) (H x) (i x) (j x))
      src encBool := by
  have last := unary_sub' hn (const 1)
  have finalRow {r : X → ℕ} (hr : ComputableInPolyTime r src encUnary) :=
    mark_time hT (unary_mul' hs (q_time hn hk hd)) (e_time hn hs hd) hr
  have left := unary_sub' hi hs
  have right := unary_sub' hj hs
  apply ite_decide (unary_lt' hi hs)
  · exact ite_decide (unary_lt' hj hs) (const false) (startBit_time hn hs hT hk hd hi hj)
  apply ite_decide (unary_lt' hj hs) (startBit_time hn hs hT hk hd hj hi)
  exact ite_decide (unary_beq hi last)
    (ite_decide (unary_beq hj last) (const false) (finalRow right))
    (ite_decide (unary_beq hj last) (finalRow left) (read_time hH left right))

theorem attach_time (hn : ComputableInPolyTime n src encUnary)
    (hs : ComputableInPolyTime s src encUnary) (hT : ComputableInPolyTime T src encUnary)
    (hk : ComputableInPolyTime k src encUnary) (hd : ComputableInPolyTime d src encUnary)
    (hH : ComputableInPolyTime H src encBoard) :
    ComputableInPolyTime (fun x => attach (n x) (s x) (T x) (k x) (d x) (H x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  exact bit_time (hn.comp p.fst') (hs.comp p.fst') (hT.comp p.fst') (hk.comp p.fst')
    (hd.comp p.fst') (hH.comp p.fst') p.snd' (snd _ encUnary)

theorem middle_time (hs : ComputableInPolyTime s src encUnary)
    (hT : ComputableInPolyTime T src encUnary) (hH : ComputableInPolyTime H src encBoard) :
    ComputableInPolyTime (fun x => middle (s x) (T x) (H x)) src encBoard := by
  apply make_time hT
  have p := fst (encProd src encUnary) encUnary
  exact read_time (hH.comp p.fst') (unary_add' (hs.comp p.fst') p.snd')
    (unary_add' (hs.comp p.fst') (snd _ encUnary))

end GraphCounting.Wilf.Degrees.Layout.Machine
