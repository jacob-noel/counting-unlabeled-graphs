module

public import GraphCounting.Wilf.DegreeWeightedOrbitCycles
public import GraphCounting.Wilf.DegreeOutsideCount
public import GraphCounting.Wilf.DegreeScanTime

/-! # The scalar factor of a pair orbit in §11.3

The two endpoints supply the cost of one pair. Including the orbit
also contributes one power of the cycle variable for each neighbor of
a representative vertex. The same formula covers an orbit within one
cycle, including an antipodal pair, and an orbit between two cycles.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine Fourier.Machine

def orbitValue (m n : ℕ) (h : Header) (xs : List (List ℕ)) (i j : ℕ) : List ℕ :=
  let G := make n (onOrbit n h i j)
  cycleProduct m n h fun v => baseCodec.pow m (xs.getD v []) (degree n G v)

def orbitTerm (m n : ℕ) (h : Header) (xs : List (List ℕ)) (t : List ℕ)
    (i j : ℕ) (e : Bool) : List ℕ :=
  baseCodec.mul m (baseCodec.pow m t (outsideCost n h (n*i+j) e))
    (if e then orbitValue m n h xs i j else baseCodec.nat m 1)

section Correctness

open scoped Classical

variable {n : ℕ} (m : ℕ) (b : Table.Sides n) (x : Cycles (Table.rep b.1) → Scalar m)
    (t : Scalar m) {i j : Fin n}

theorem orbitValue_eq (ne : i ≠ j) :
    orbitValue m n (header b)
      (Table.cycleWord (Table.rep b.1) (fun c => baseCodec.encode m (x c))) i.val j.val =
      baseCodec.encode m (orbitWeight x (pairClass (Table.rep b.1) i j ne)) := by
  let o := pairClass (Table.rep b.1) i j ne
  have matrix : make n (onOrbit n (header b) i.val j.val) = board (orbitGraph o) := by
    apply make_eq
    intro u v
    exact Bool.eq_iff_iff.mpr ((onOrbit_iff b ne u v).trans decide_eq_true_iff.symm)
  rw [orbitValue,orbit_degree_product,matrix]
  apply cycleProduct_eq m b _ (fun c => x c ^ cycleDegree (orbitGraph o) c)
  intro v
  rw [Table.cycleWord,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact v.isLt),
    List.getElem_ofFn,degree_eq,Cost.degree_at (orbitGraph_fixed o) rfl]
  exact baseCodec.pow_eq m _ _

/-- A column may supply the endpoints in either order. The key does
not have to be the least representative of its orbit. -/
theorem pairCost_eq (ne : i ≠ j) (e : Bool) :
    outsideCost n (header b) (n*i.val+j.val) e =
      orbitCost b.2 (pairClass (Table.rep b.1) i j ne) (e = true) := by
  have fee (s : Bool) : (if s = e then 0 else 1) = endCost (e = true) s := by
    cases s <;> cases e <;> simp [endCost]
  simp only [outsideCost,Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt),Nat.div_eq_of_lt j.isLt,
    add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,orbitSize_eq b ne,header_side,fee,
    orbitCost_pair]

theorem orbitTerm_eq (ne : i ≠ j) (e : Bool) :
    orbitTerm m n (header b)
      (Table.cycleWord (Table.rep b.1) (fun c => baseCodec.encode m (x c)))
      (baseCodec.encode m t) i.val j.val e =
      baseCodec.encode m (t ^ orbitCost b.2 (pairClass (Table.rep b.1) i j ne) (e = true) *
        (if e then orbitWeight x (pairClass (Table.rep b.1) i j ne) else 1)) := by
  rw [orbitTerm,pairCost_eq b ne,baseCodec.pow_eq,orbitValue_eq m b x ne,
    baseCodec.nat_eq,Nat.cast_one]
  split <;> exact baseCodec.mul_eq _ _ _

end Correctness

section Time

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {m n i j : X → ℕ} {h : X → Header}
    {xs : X → List (List ℕ)} {t : X → List ℕ} {e : X → Bool}

theorem orbitValue_time (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList (encList encNat)))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => orbitValue (m x) (n x) (h x) (xs x) (i x) (j x))
      src (encList encNat) := by
  have matrix : ComputableInPolyTime
      (fun x => make (n x) (onOrbit (n x) (h x) (i x) (j x))) src encBoard := by
    apply make_time hn
    have p := fst (encProd src encUnary) encUnary
    exact onOrbit_time (hn.comp p.fst') (hh.comp p.fst') (hi.comp p.fst') (hj.comp p.fst')
      p.snd' (snd _ encUnary)
  apply cycleProduct_time hm hn hh
  have y := fst src encUnary
  have v := snd src encUnary
  exact baseCodec.pow_poly (hm.comp y) (listGetDWithInput (hx.comp y) v [])
    (degree_time (hn.comp y) (matrix.comp y) v)

theorem orbitTerm_time (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList (encList encNat)))
    (ht : ComputableInPolyTime t src (encList encNat))
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary)
    (he : ComputableInPolyTime e src encBool) :
    ComputableInPolyTime (fun x => orbitTerm (m x) (n x) (h x) (xs x) (t x) (i x) (j x) (e x))
      src (encList encNat) :=
  baseCodec.mul_poly hm
    (baseCodec.pow_poly hm ht (outsideCost_time hn hh (unary_add' (unary_mul' hn hi) hj) he))
    (he.ite (orbitValue_time hm hn hh hx hi hj) (baseCodec.nat_poly hm (const 1)))

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
