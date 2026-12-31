module

public import GraphCounting.Wilf.DegreePairPrefix

/-! # The remaining offset after a partial cycle join

A cycle whose pair is still fixed contributes its original high-side
offset. The other cycles now carry nonnegative costs directly.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical

def cycleOffset (n q : ℕ) (h : Header) (w : List ℕ) :=
  cycleTotal n h fun i =>
    let p := pairAt n q h w i
    if p.1 then Cost.base n (gridLength n h i) p.2.1 else 0

def cycleDigits {n q : ℕ} {s : LocalDivision.Unrestricted.Shape n}
    (side : Cycles (Table.rep s) → Bool) (x : Cycles (Table.rep s) → ZMod q) (d : ℕ) :=
  ((Table.cycleWord (Table.rep s) (fun c => (side c,x c))).take d).map (pairDigit q)

theorem cycleOffset_eq {n q : ℕ} [NeZero q] (b : Table.Sides n)
    (side : Cycles (Table.rep b.1) → Bool) (x : Table.GridAt q b) (d : ℕ) :
    cycleOffset n q (header b) (cycleDigits side x d) =
      Cost.partialBase (Table.chosen (Table.rep b.1) d) side := by
  apply cycleTotal_eq
  intro i
  have read := pairAt_eq b side x d i
  dsimp only [cycleDigits]
  split
  next seen =>
    have mem := read.1.mp seen
    rw [ite_eq_left mem,gridLength_eq,read.2 mem]
  next unseen => exact (ite_eq_right (mt read.1.mpr unseen)).symm

theorem cycleOffset_time {X : Type} {src : X ↪ List Bool} {n q : X → ℕ}
    {h : X → Header} {w : X → List ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hq : ComputableInPolyTime q src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => cycleOffset (n x) (q x) (h x) (w x)) src encUnary := by
  apply cycleTotal_time hn hh
  have x := fst src encUnary
  have i := snd src encUnary
  have p := pairAt_time (hn.comp x) (hq.comp x) (hh.comp x) (hw.comp x) i
  have r := gridLength_time (hn.comp x) (hh.comp x) i
  exact p.fst'.ite (p.snd'.fst'.ite (unary_mul' r (unary_sub' (hn.comp x) (const 1)))
    (const 0)) (const 0)

end GraphCounting.Wilf.Degrees.Reserve.Machine
