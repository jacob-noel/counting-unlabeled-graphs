module

public import GraphCounting.Wilf.DegreeDoubleMean
import Mathlib.Data.List.GetD

/-! # The partially evaluated determinant of §11.3

Each assigned row uses its single grid point. An unassigned row uses
the mean of its evaluations. The determinant therefore needs only one
matrix at each prefix. The scalar for a row evaluation is supplied by
the cycle product, and the kernel is the same as in §9.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Fourier.Machine

open Insertion
open LocalDivision (partialRows)
open Turing.MultiTapeTM ComputableInPolyTime

def markedEntry (m : ℕ) (f : ℕ → Word) (i j t : ℕ) :=
  codec.mul m (f t) (column m i t j)

def mixedEntry (m : ℕ) (f : ℕ → Word) (w : List ℕ) (i j : ℕ) :=
  if i < w.length then markedEntry m f i j (w.getD i 0)
  else mean m (markedEntry m f i j)

def mixedDet (m n : ℕ) (f : ℕ → Word) (w : List ℕ) :=
  codec.mul m (codec.pow m (normal m) w.length)
    (LocalDivision.Determinant.compute codec m (n+1) (minus m) (mixedEntry m f w))

section Correctness

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} (m : ℕ)

variable (X : Cycles σ → Value m) (f : ℕ → Word)
    (ok : ∀ t : ℕ, f t = enc m
      (∏ c, rowFactor (g m) (cycleLen c) (mark (z m) X c) (t : ZMod (H m))))

include ok

theorem markedEntry_eq (i j : Fin (n+1)) (t : ℕ) :
    markedEntry m f i.val j.val t = enc m (markedRows (g m) (z m) X i t j) := by
  rw [markedEntry,ok,column_cast m i j,codec.mul_eq]
  rfl

theorem mixedEntry_eq (w : List (ZMod (H m))) (i j : Fin (n+1)) :
    mixedEntry m f (w.map ZMod.val) i.val j.val =
      enc m (partialRows (g m).normal (markedRows (g m) (z m) X) w i j) := by
  rw [mixedEntry,List.length_map,partialRows,Matrix.of_apply]
  by_cases hi : i.val < w.length
  · rw [ite_eq_left hi,dite_eq_left hi,List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map,markedEntry_eq m X f ok i j,ZMod.natCast_zmod_val]
  · rw [ite_eq_right hi,dite_eq_right hi]
    exact mean_eq m _ (fun t => markedRows (g m) (z m) X i t j) (markedEntry_eq m X f ok i j)

theorem mixedDet_eq (w : List (ZMod (H m))) :
    mixedDet m n f (w.map ZMod.val) =
      enc m ((g m).normal ^ w.length * (partialRows (g m).normal (markedRows (g m) (z m) X) w).det) := by
  rw [mixedDet,List.length_map,normal_eq,codec.pow_eq,
    LocalDivision.Determinant.compute_eq codec _ (minus_eq m) (mixedEntry_eq m X f ok w),
    codec.mul_eq]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m n i j t : X → ℕ}
    {f : X → ℕ → Word} {w : X → List ℕ}

theorem markedEntry_time (hm : ComputableInPolyTime m src encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2) (encProd src encUnary) encWord)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary)
    (ht : ComputableInPolyTime t src encUnary) :
    ComputableInPolyTime (fun x => markedEntry (m x) (f x) (i x) (j x) (t x)) src encWord :=
  codec.mul_poly hm (hf.comp (id'.prod ht)) (efficient.kernel_poly hm hi ht hj)

theorem mixedEntry_time (hm : ComputableInPolyTime m src encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2) (encProd src encUnary) encWord)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    LocalDivision.Determinant.Efficient src encWord (fun x => mixedEntry (m x) (f x) (w x)) := by
  let pair := encProd (encProd src encUnary) encUnary
  have p := fst (encProd src encUnary) encUnary
  have x := p.fst'
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  have arg := fst pair encUnary
  have wt := hw.comp x
  apply ite_decide (unary_lt' i wt.length_list')
  · exact markedEntry_time (hm.comp x) (hf.comp ((x.comp arg).prod (snd pair encUnary)))
      i j (listGetDWithInput wt i 0)
  · apply mean_time (hm.comp x)
    have q := fst (encProd pair encUnary) encUnary
    exact markedEntry_time (hm.comp (x.comp arg))
      (hf.comp (((x.comp arg).comp q).prod (snd _ encUnary)))
      (i.comp arg) (j.comp arg) (snd pair encUnary)

theorem mixedDet_time (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary)
    (hf : ComputableInPolyTime (fun p : X × ℕ => f p.1 p.2) (encProd src encUnary) encWord)
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => mixedDet (m x) (n x) (f x) (w x)) src encWord :=
  codec.mul_poly hm (codec.pow_poly hm (normal_time.comp hm) hw.length_list')
    (LocalDivision.Determinant.compute_poly codec hm (unary_add' hn (const 1))
      (minus_time.comp hm) (mixedEntry_time hm hf hw))

end Time

end GraphCounting.Wilf.Fourier.Machine
