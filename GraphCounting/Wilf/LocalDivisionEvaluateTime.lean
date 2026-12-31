module

public import GraphCounting.Wilf.LocalDivisionEvaluate
import GraphCounting.Wilf.Membership.PartitionTime

/-! # Time for the edge computations of Figure 10.1

Only the local factors in the symmetric columns are inputs to the
arithmetic. The number of grid points, the number of vertices and all
multiplicities are unary. Class sizes and factorials are binary.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Unrestricted.Data

open Turing.MultiTapeTM ComputableInPolyTime
open GraphCounting.Wilf.Membership.PartitionWord (centralizer_poly)

variable {X K Y : Type} {src : X ↪ List Bool} {dst : K ↪ List Bool}
  {A : X → Type} [∀ x, CommRing (A x)] {d : X → Data K}

/-- Uniform access to the factors, without materializing a vector of
all types or all tuples. -/
structure Efficient (src : X ↪ List Bool) (dst : K ↪ List Bool) (d : X → Data K) : Prop where
  minus : ComputableInPolyTime (fun x => (d x).minus) src dst
  normal : ComputableInPolyTime (fun x => (d x).normal) src dst
  kernel : ComputableInPolyTime (fun p => (d p.1.1.1).kernel p.1.1.2 p.1.2 p.2)
    (encProd (encProd (encProd src encUnary) encUnary) encUnary) dst
  outside : ComputableInPolyTime (fun p => (d p.1).outside p.2) (encProd src encUnary) dst
  symbol : Determinant.Efficient src dst (fun x => (d x).symbol)

namespace Efficient

variable (C : Codec src A dst) (D : Efficient src dst d)
  {input : Y ↪ List Bool} {x : Y → X} {n h i j t : Y → ℕ} {u w p v : Y → List ℕ}

include D

theorem kernel_poly (hx : ComputableInPolyTime x input src)
    (hi : ComputableInPolyTime i input encUnary) (ht : ComputableInPolyTime t input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun y => (d (x y)).kernel (i y) (t y) (j y)) input dst :=
  D.kernel.comp (((hx.prod hi).prod ht).prod hj)

theorem rowEntry_poly (hx : ComputableInPolyTime x input src)
    (hp : ComputableInPolyTime p input (encList encUnary))
    (hi : ComputableInPolyTime i input encUnary) (ht : ComputableInPolyTime t input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun y => rowEntry C (x y) (d (x y)) (p y) (i y) (t y) (j y))
      input dst := by
  apply C.mul_poly hx _ (D.kernel_poly hx hi ht hj)
  apply C.prod_poly hx
  apply mapWithInput hp
  have par := fst input encUnary
  exact D.symbol.get (hx.comp par) (snd input encUnary) (ht.comp par)

theorem mixed_poly (hx : ComputableInPolyTime x input src)
    (hh : ComputableInPolyTime h input encUnary)
    (hp : ComputableInPolyTime p input (encList encUnary))
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    Determinant.Efficient input dst (fun y => mixed C (x y) (d (x y)) (h y) (p y) (u y)) := by
  let pair := encProd (encProd input encUnary) encUnary
  have par := fst' (fst (encProd input encUnary) encUnary)
  have i := snd' (fst (encProd input encUnary) encUnary)
  have j := snd (encProd input encUnary) encUnary
  have index := hx.comp par
  have prev := hu.comp par
  have parts := hp.comp par
  apply ite_decide (unary_lt' i prev.length_list')
    (D.rowEntry_poly C index parts i (listGetDWithInput prev i 0) j)
  apply C.mul_poly index (D.normal.comp index)
  apply C.sum_poly index
  apply mapWithInput (range.comp (hh.comp par))
  have arg := fst pair encUnary
  exact D.rowEntry_poly C (index.comp arg) (parts.comp arg) (i.comp arg) (snd pair encUnary)
    (j.comp arg)

theorem cycle_poly (hx : ComputableInPolyTime x input src)
    (hv : ComputableInPolyTime v input (encList encUnary))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun y => cycle C (x y) (d (x y)) (v y) (t y)) input dst := by
  apply C.mul_poly hx (D.outside.comp (hx.prod ht))
  apply C.prod_poly hx
  apply mapWithInput hv
  have par := fst input encUnary
  exact D.symbol.get (hx.comp par) (ht.comp par) (snd input encUnary)

variable [Inhabited K]

theorem row_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary) (hh : ComputableInPolyTime h input encUnary)
    (hw : ComputableInPolyTime w input (encList encUnary))
    (hu : ComputableInPolyTime u input (encList encUnary)) :
    ComputableInPolyTime (fun y => row C (x y) (d (x y)) (n y) (h y) (w y) (u y))
      input dst := by
  have p := Column.parts_poly hw
  have size := binary_div' (binary_factorial.comp hn) (centralizer_poly p)
  have det := Determinant.compute_poly C hx (unary_add' hn (const 1))
    (D.minus.comp hx) (D.mixed_poly C hx hh p hu)
  apply C.mul_poly hx (C.nat_poly hx size)
  apply C.mul_poly hx _ (C.mul_poly hx (C.pow_poly hx (D.normal.comp hx) hu.length_list') det)
  apply C.prod_poly hx
  apply mapWithInput p
  exact D.outside.comp ((hx.comp (fst input encUnary)).prod (snd input encUnary))

theorem kernelDet_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary)
    (hv : ComputableInPolyTime v input (encList encUnary)) :
    ComputableInPolyTime (fun y => kernelDet C (x y) (d (x y)) (n y) (v y)) input dst := by
  have size := unary_add' hn (const 1)
  apply C.mul_poly hx (C.pow_poly hx (D.normal.comp hx) size)
  apply Determinant.compute_poly C hx size (D.minus.comp hx)
  have par := fst' (fst (encProd input encUnary) encUnary)
  have i := snd' (fst (encProd input encUnary) encUnary)
  have j := snd (encProd input encUnary) encUnary
  exact D.kernel_poly (hx.comp par) i (listGetDWithInput (hv.comp par) i 0) j

theorem column_poly (hx : ComputableInPolyTime x input src)
    (hn : ComputableInPolyTime n input encUnary)
    (hv : ComputableInPolyTime v input (encList encUnary))
    (hw : ComputableInPolyTime w input (encList encUnary)) :
    ComputableInPolyTime (fun y => column C (x y) (d (x y)) (n y) (v y) (w y))
      input dst := by
  have par := fst input encUnary
  exact Column.evaluate_poly C hx hn (D.kernelDet_poly C hx hn hv)
    (D.cycle_poly C (hx.comp par) (hv.comp par) (snd input encUnary)) hw

end Efficient

end GraphCounting.Wilf.LocalDivision.Unrestricted.Data
