module

public import GraphCounting.Wilf.DegreeWeightedProduct
public import GraphCounting.Wilf.DegreePatternCopies
public import GraphCounting.Wilf.DegreeWeightType

/-! # Reading the pattern edge of Table 11.1

A numeric prefix supplies the orbit restrictions for the product. We
sum the cost coefficients, multiply by the class size and only then
read the first cyclotomic coordinate. This implements ReadsProduct
on the grid chosen by the verifier.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def scaledResidue (m n : ℕ) (h : Header) (y : List ℕ) : ℕ :=
  (baseCodec.mul m (baseCodec.nat m (typeMass n h)) y).getD 0 0

def patternResidue (m a k : ℕ) (bits : List Bool) (h : Header) (xs u : List ℕ) : ℕ :=
  scaledResidue m bits.length h
    (costAverage m (bits.length*k) (weightedPoint m a bits h xs u))

section Time

variable {X : Type} {src : X ↪ List Bool} {m n a k : X → ℕ}
    {bits : X → List Bool} {h : X → Header} {xs u y : X → List ℕ}

theorem scaledResidue_time (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime y src (encList encNat)) :
    ComputableInPolyTime (fun x => scaledResidue (m x) (n x) (h x) (y x)) src encNat :=
  listGetDWithInput (baseCodec.mul_poly hm
    (baseCodec.nat_poly hm (typeMass_time hn hh)) hy) (const 0) 0

theorem patternResidue_time (hm : ComputableInPolyTime m src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hk : ComputableInPolyTime k src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary))
    (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime
      (fun x => patternResidue (m x) (a x) (k x) (bits x) (h x) (xs x) (u x)) src encNat := by
  have n := length_bits.comp hb
  apply scaledResidue_time hm n hh
  apply costAverage_time hm (unary_mul' n hk)
  have x := fst src (encList encNat)
  exact weightedPoint_time (hm.comp x) (ha.comp x) (hb.comp x) (hh.comp x) (hx.comp x)
    (hu.comp x) (snd _ _)

end Time

open scoped Classical

variable {n a : ℕ} (m : ℕ) (b : Table.Sides n)

theorem scaledResidue_eq (t : Scalar m) :
    scaledResidue m n (header b) (baseCodec.encode m t) =
      (Fourier.project (N m).factorial (Fourier.Machine.H m)
        ((Membership.M n b.1.val : Scalar m) * t)).val := by
  rw [scaledResidue,typeMass_eq,Table.type_rep,baseCodec.nat_eq,baseCodec.mul_eq,scalarProject_eq]

def gridIndices {q : ℕ} {b : Table.Sides n} (x : Table.GridAt q b) :=
  Table.cycleWord (Table.rep b.1) (fun c => (x c).val)

theorem readsProduct (same : N m = n) (ha : 0 < a) (k : ℕ)
    (bits : List Bool) (len : bits.length = n) (x : Table.GridAt (Fourier.Machine.H m) b) :
    ReadsProduct ha k (allowedSet bits) (same ▸ large m) b x
      (patternResidue m a k bits (header b) (gridIndices x)) := by
  subst n
  intro P d hd
  let u := (retainedWord b ha k P).take d
  have depth : u.length = d := by
    rw [List.length_take,retainedWord_length,min_eq_left hd]
  have ok : agreesUpTo (numericWord b ha P.val) u := by rw [agreesUpTo,depth]; rfl
  have eval := weightedPoint_eq m b ha P.val u ok bits len x
  rw [depth] at eval
  have wide : Fourier.degreeCap (N m) < Fourier.Machine.H m :=
    (Nat.le_add_right _ _).trans_lt (Fourier.Machine.wide m)
  rw [patternResidue,len,gridIndices,costAverage_eq _ _ _ _ eval,scaledResidue_eq,
    ← Table.patternEdge_mean ha k _ _ wide]

end GraphCounting.Wilf.Degrees.Reserve.Machine
