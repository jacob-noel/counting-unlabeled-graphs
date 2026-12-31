module

public import GraphCounting.Wilf.DegreeWeightedColumns
public import GraphCounting.Wilf.DegreeWeightedOutside
public import GraphCounting.Wilf.DegreeWeightedOrbit
public import GraphCounting.Wilf.DegreeWeightedFilter
public import GraphCounting.Wilf.DegreeScalarMean
public import GraphCounting.Wilf.DegreePrefixCount

/-! # The weighted product at one grid point of the cost variable

The prefix determines the restrictions in each column and outside
orbit. A single cycle weight is then applied to every graph in the
resulting sum.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def weightedProduct (m n a : ℕ) (h : Header) (u : List ℕ) (xs : List (List ℕ)) (t : List ℕ) :=
  let w := orbitTerm m n h xs t
  let v := u.drop ((columnKeys n a h).length * (a+1))
  baseCodec.mul m (weightedColumns m n a h u w) (weightedOutside m n a h v w)

def weightedPoint (m a : ℕ) (bits : List Bool) (h : Header) (xs u t : List ℕ) :=
  baseCodec.mul m (weightedProduct m bits.length a h u (xs.map (scalarPoint m)) t)
    (gridFilter m bits h xs)

section Correctness

open scoped Classical

variable {n a : ℕ} (m : ℕ) (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (u : List ℕ) (ok : agreesUpTo (numericWord b ha P) u)

include ok

theorem weightedProduct_eq (x : Cycles (Table.rep b.1) → Scalar m) (t : Scalar m) :
    weightedProduct m n a (header b) u
      (Table.cycleWord (Table.rep b.1) (fun c => baseCodec.encode m (x c)))
      (baseCodec.encode m t) =
      baseCodec.encode m ((wordCut ha P u.length).product (scalarOrbit b.2 x t)) := by
  obtain ⟨cols,bits,_⟩ := (word_parts_iff b ha P u).mp ok
  let w := orbitTerm m n (header b)
    (Table.cycleWord (Table.rep b.1) (fun c => baseCodec.encode m (x c))) (baseCodec.encode m t)
  have hw (i j : Fin n) (ne : i ≠ j) (e : Bool) :
      w i.val j.val e = baseCodec.encode m
        (scalarOrbit b.2 x t (pairClass (Table.rep b.1) i j ne) (e = true)) := by
    rw [scalarOrbit]
    have term := orbitTerm_eq m b x t ne e
    cases e <;> simpa [w] using term
  simp only [weightedProduct,(keys_lengths b ha).1]
  rw [weightedColumns_eq m b ha P u cols w _ hw,
    weightedOutside_eq m b ha P u.length _ List.length_drop bits w _ hw,baseCodec.mul_eq]
  unfold Prefix.product
  congr 3
  ext
  simp

theorem weightedPoint_eq (bits : List Bool) (len : bits.length = n)
    (x : Table.GridAt (Fourier.Machine.H m) b) (t : Scalar m) :
    weightedPoint m a bits (header b) (Table.cycleWord (Table.rep b.1) (fun c => (x c).val))
      u (baseCodec.encode m t) =
      baseCodec.encode m ((wordCut ha P u.length).product
        (scalarOrbit b.2 (fun c => (scalarGrid m).point (x c)) t) *
        filterWeight (scalarGrid m) (allowedSet bits) b.2 x) := by
  have points : (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)).map (scalarPoint m) =
      Table.cycleWord (Table.rep b.1) (fun c => baseCodec.encode m ((scalarGrid m).point (x c))) := by
    simp only [Table.cycleWord,List.map_ofFn,Function.comp_def,scalarPoint_eq,ZMod.natCast_zmod_val]
  rw [weightedPoint,len,gridFilter_eq m bits len b x,points,weightedProduct_eq m b ha P u ok,
    baseCodec.mul_eq]

end Correctness

variable {X : Type} {src : X ↪ List Bool} {m n a : X → ℕ} {h : X → Header}
    {u t xs : X → List ℕ} {bits : X → List Bool}

theorem weightedProduct_time {points : X → List (List ℕ)}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hp : ComputableInPolyTime points src (encList (encList encNat)))
    (ht : ComputableInPolyTime t src (encList encNat)) :
    ComputableInPolyTime
      (fun x => weightedProduct (m x) (n x) (a x) (h x) (u x) (points x) (t x))
      src (encList encNat) := by
  have x := fst src (encProd encUnary (encProd encUnary encBool))
  have args := snd src (encProd encUnary (encProd encUnary encBool))
  have w := orbitTerm_time (hm.comp x) (hn.comp x) (hh.comp x) (hp.comp x) (ht.comp x)
    args.fst' args.snd'.fst' args.snd'.snd'
  have offset := unary_mul' (columnKeys_time hn ha hh).length_list' (unary_add' ha (const 1))
  exact baseCodec.mul_poly hm (weightedColumns_time hm hn ha hh hu w)
    (weightedOutside_time hm hn ha hh (listDropWithInput hu offset) w)

theorem weightedPoint_time (hm : ComputableInPolyTime m src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hb : ComputableInPolyTime bits src encBits)
    (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hu : ComputableInPolyTime u src (encList encUnary))
    (ht : ComputableInPolyTime t src (encList encNat)) :
    ComputableInPolyTime (fun x => weightedPoint (m x) (a x) (bits x) (h x) (xs x) (u x) (t x))
      src (encList encNat) := by
  have points : ComputableInPolyTime (fun x => (xs x).map (scalarPoint (m x)))
      src (encList (encList encNat)) := by
    apply mapWithInput hx
    exact scalarPoint_time (hm.comp (fst src encUnary)) (snd _ _)
  exact baseCodec.mul_poly hm (weightedProduct_time hm (length_bits.comp hb) ha hh hu points ht)
    (gridFilter_time hm hb hh hx)

end GraphCounting.Wilf.Degrees.Reserve.Machine
