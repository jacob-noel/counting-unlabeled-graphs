module

public import GraphCounting.Wilf.DegreeDoubleMean
public import GraphCounting.Wilf.DegreeGridOffset
public import GraphCounting.Wilf.DegreePatternReader

/-! # Applying the cost substitution to each cycle

The row factor and its outside correction share a single marked
variable. Its two grid arguments track the two signs in (11.3).
The degree filter is constant in z and can be lifted from the
calculation on the pattern side of the same edge.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine LocalDivision
open Turing.MultiTapeTM ComputableInPolyTime

def costMark (m r : ℕ) (high : Bool) (j : ℕ) (u v : Word) : Word :=
  codec.mul m (codec.mul m (point m j) (codec.pow m (if high then v else u) r))
    (codec.pow m (variableZ m) r)

def rowMark (m n : ℕ) (h : Header) (xs : List ℕ) (u v : Word) (i : ℕ) :=
  costMark m (gridLength n h i) (h.2.getD i false) (xs.getD i 0) u v

def rowCorrection (m n : ℕ) (h : Header) (xs : List ℕ) (u v : Word) :=
  seriesCycleProduct m n h fun i => markedCorrection m (rowMark m n h xs u v i)

def rowProduct (m n : ℕ) (h : Header) (xs : List ℕ) (u v : Word) (t : ℕ) :=
  seriesCycleProduct m n h fun i =>
    markedFactor m (gridLength n h i) (rowMark m n h xs u v i) t

def rowFilter (m : ℕ) (bits : List Bool) (h : Header) (xs : List ℕ) :=
  (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant m (gridFilter m bits h xs)

section Correctness

variable {n : ℕ} (m : ℕ) (b : Table.Sides n) (x : Table.GridAt (Fourier.Machine.H m) b)
    (u v : Value m)

theorem costMark_eq (r : ℕ) (high : Bool) (j : ZMod (Fourier.Machine.H m)) :
    costMark m r high j.val (enc m u) (enc m v) =
      enc m ((g m).point j * (if high then v else u)^r * Fourier.Machine.z m ^ r) := by
  rw [costMark,point_eq,ZMod.natCast_zmod_val,variableZ_eq]
  split <;> rw [codec.pow_eq,codec.mul_eq,codec.pow_eq,codec.mul_eq]

theorem rowMark_eq (i : Fin n) :
    rowMark m n (header b) (gridIndices x) (enc m u) (enc m v) i.val =
      enc m (Fourier.mark (Fourier.Machine.z m) (Cost.twoMarkers (g m) b.2 x u v) (classOf (Table.rep b.1) i)) := by
  rw [rowMark,gridLength_eq,header_side,gridIndices,Table.cycleWord,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  exact costMark_eq m u v _ _ _

theorem rowCorrection_eq :
    rowCorrection m n (header b) (gridIndices x) (enc m u) (enc m v) =
      enc m (_root_.Ring.inverse (outside (marks (Fourier.Machine.z m) (Cost.twoMarkers (g m) b.2 x u v)))) := by
  rw [outside_product Fourier.Truncated.z_nil]
  apply seriesCycleProduct_eq
  intro i
  rw [rowMark_eq]
  exact markedCorrection_eq m (Fourier.mark_nil Fourier.Truncated.z_nil _ _)

theorem rowProduct_eq (t : ℕ) :
    rowProduct m n (header b) (gridIndices x) (enc m u) (enc m v) t =
      enc m (∏ c, Fourier.rowFactor (g m) (cycleLen c)
        (Fourier.mark (Fourier.Machine.z m) (Cost.twoMarkers (g m) b.2 x u v) c) t) := by
  apply seriesCycleProduct_eq
  intro i
  rw [rowMark_eq,gridLength_eq]
  exact markedFactor_cast m _ (Fourier.mark_nil Fourier.Truncated.z_nil _ _) _

theorem rowFilter_eq (bits : List Bool) (len : bits.length = n) :
    rowFilter m bits (header b) (gridIndices x) =
      enc m (filterWeight (g m) (allowedSet bits) b.2 x) := by
  rw [rowFilter,gridIndices,gridFilter_eq m bits len b x,Fourier.Machine.g,Fourier.points,filter_map]
  exact (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant_eq m _

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m n r i j t : X → ℕ} {high : X → Bool}
    {h : X → Header} {xs : X → List ℕ} {u v : X → Word} {bits : X → List Bool}

theorem costMark_time (hm : ComputableInPolyTime m src encUnary)
    (hr : ComputableInPolyTime r src encUnary) (hs : ComputableInPolyTime high src encBool)
    (hj : ComputableInPolyTime j src encUnary) (hu : ComputableInPolyTime u src encWord)
    (hv : ComputableInPolyTime v src encWord) :
    ComputableInPolyTime (fun x => costMark (m x) (r x) (high x) (j x) (u x) (v x))
      src encWord :=
  codec.mul_poly hm (codec.mul_poly hm (point_time hm hj) (codec.pow_poly hm (hs.ite hv hu) hr))
    (codec.pow_poly hm (variableZ_time.comp hm) hr)

theorem rowFilter_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => rowFilter (m x) (bits x) (h x) (xs x)) src encWord :=
  (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant_poly.comp
    (hm.prod (gridFilter_time hm hb hh hx))

variable (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hx : ComputableInPolyTime xs src (encList encUnary))
    (hu : ComputableInPolyTime u src encWord) (hv : ComputableInPolyTime v src encWord)

include hm hn hh hx hu hv

theorem rowMark_time (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => rowMark (m x) (n x) (h x) (xs x) (u x) (v x) (i x))
      src encWord :=
  costMark_time hm (gridLength_time hn hh hi)
    (listGetDWithInput (bitsToList.comp hh.snd') hi false) (listGetDWithInput hx hi 0) hu hv

theorem rowCorrection_time :
    ComputableInPolyTime (fun x => rowCorrection (m x) (n x) (h x) (xs x) (u x) (v x))
      src encWord := by
  apply seriesCycleProduct_time hm hn hh
  have x := fst src encUnary
  exact markedCorrection_time (hm.comp x) (rowMark_time (hm.comp x) (hn.comp x) (hh.comp x)
    (hx.comp x) (hu.comp x) (hv.comp x) (snd _ _))

theorem rowProduct_time (ht : ComputableInPolyTime t src encUnary) :
    ComputableInPolyTime (fun x => rowProduct (m x) (n x) (h x) (xs x) (u x) (v x) (t x))
      src encWord := by
  apply seriesCycleProduct_time hm hn hh
  have x := fst src encUnary
  have i := snd src encUnary
  exact markedFactor_time (hm.comp x) (gridLength_time (hn.comp x) (hh.comp x) i)
    (rowMark_time (hm.comp x) (hn.comp x) (hh.comp x) (hx.comp x) (hu.comp x) (hv.comp x) i)
    (ht.comp x)

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
