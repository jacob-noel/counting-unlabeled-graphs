module

public import GraphCounting.Wilf.DegreeMarkedRows
public import GraphCounting.Wilf.DegreeRowFactors
public import GraphCounting.Wilf.DegreeRowCut

/-! # Reading a determinant edge in Table 11.1

For each cost evaluation multiply the outside correction, the mixed
determinant and the degree filter. The window acts on their product.
Then sum the z coefficients and include the size of the conjugacy
class before reading the residue.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def rowPoint (m : ℕ) (bits : List Bool) (h : Header) (xs w : List ℕ) (u v : Word) :=
  let n := bits.length
  let det := mixedDet m n (rowProduct m n h xs u v) w
  codec.mul m (codec.mul m (rowCorrection m n h xs u v) det) (rowFilter m bits h xs)

def rowResidue (m k : ℕ) (bits : List Bool) (h : Header) (xs w : List ℕ) :=
  let n := bits.length
  let value := windowMean m (gridOffset n h) (n*k) (rowPoint m bits h xs w)
  scaledResidue m n h (baseCodec.sum m value)

section Time

variable {X : Type} {src : X ↪ List Bool} {m k : X → ℕ} {bits : X → List Bool}
    {h : X → Header} {xs w : X → List ℕ} {u v : X → Word}

theorem rowPoint_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary))
    (hu : ComputableInPolyTime u src encWord) (hv : ComputableInPolyTime v src encWord) :
    ComputableInPolyTime (fun x => rowPoint (m x) (bits x) (h x) (xs x) (w x) (u x) (v x))
      src encWord := by
  have n := length_bits.comp hb
  have x := fst src encUnary
  have prod := rowProduct_time (hm.comp x) (n.comp x) (hh.comp x) (hx.comp x) (hu.comp x)
    (hv.comp x) (snd src encUnary)
  exact codec.mul_poly hm (codec.mul_poly hm (rowCorrection_time hm n hh hx hu hv)
    (mixedDet_time hm n prod hw)) (rowFilter_time hm hb hh hx)

theorem rowResidue_time (hm : ComputableInPolyTime m src encUnary)
    (hk : ComputableInPolyTime k src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => rowResidue (m x) (k x) (bits x) (h x) (xs x) (w x))
      src encNat := by
  have n := length_bits.comp hb
  apply scaledResidue_time hm n hh
  apply baseCodec.sum_poly hm
  apply windowMean_time hm (gridOffset_time n hh) (unary_mul' n hk)
  have x := fst src (encProd encWord encWord)
  have uv := snd src (encProd encWord encWord)
  exact rowPoint_time (hm.comp x) (hb.comp x) (hh.comp x) (hx.comp x) (hw.comp x) uv.fst' uv.snd'

end Time

open scoped Classical

variable {n : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)
    (b : Table.Sides n) (x : Table.GridAt (Fourier.Machine.H m) b)
    (w : List (ZMod (Fourier.Machine.H m)))

include len

theorem rowPoint_eq (u v : Value m) :
    rowPoint m bits (header b) (gridIndices x) (w.map ZMod.val) (enc m u) (enc m v) =
      enc m (Cost.mixedValue (g m) (Fourier.Machine.z m) (allowedSet bits) b.2 x w u v) := by
  dsimp only [rowPoint,Cost.mixedValue]
  rw [len,rowCorrection_eq,mixedDet_eq m _ _ (rowProduct_eq m b x u v),
    rowFilter_eq m b x bits len,codec.mul_eq,codec.mul_eq]

theorem rowResidue_eq (k : ℕ) (same : N m = n) (le : w.length ≤ n+1) :
    rowResidue m k bits (header b) (gridIndices x) (w.map ZMod.val) =
      (Fourier.project n.factorial (Fourier.Machine.H m)
        ((Table.determinantTree n (Fourier.Machine.H m)).value
          (Table.row k (allowedSet bits) (same ▸ large m)) ⟨b,x⟩ w)).val := by
  subst same
  have wide : Fourier.degreeCap (N m) < Fourier.Machine.H m :=
    (Nat.le_add_right _ _).trans_lt (Fourier.Machine.wide m)
  dsimp only [rowResidue]
  rw [len,gridOffset_eq,windowMean_eq _ _ _ _ _ (rowPoint_eq m bits len b x w),base_sum,
    scaledResidue_eq,Table.determinantTree_cut b x k _ _ wide w le]

end GraphCounting.Wilf.Degrees.Reserve.Machine
