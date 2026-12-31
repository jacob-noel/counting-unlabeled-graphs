module

public import GraphCounting.Wilf.DegreeOrbitOrderTime
public import GraphCounting.Wilf.DegreeWeightLayoutCorrect
public import GraphCounting.Wilf.InsertionStripOrbits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Counting the two choices of an outside orbit in Lemma 11.1

Rotating a representative may return it with exchanged ends. To count
each unordered pair once, we form the adjacency matrix of the orbit
and halve its degree sum. Each endpoint then contributes one mark
per pair precisely when its bit differs from its side.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine

def onOrbit (n : ℕ) (h : Header) (i j u v : ℕ) : Bool :=
  decide (u ≠ v) && (List.range (n*n)).any fun t =>
    let x := (orbitStep n h)^[t] i
    let y := (orbitStep n h)^[t] j
    (decide (x = u) && decide (y = v)) || (decide (x = v) && decide (y = u))

def orbitSize (n : ℕ) (h : Header) (i j : ℕ) : ℕ :=
  (digits n (make n (onOrbit n h i j))).sum / 2

def outsideCost (n : ℕ) (h : Header) (key : ℕ) (e : Bool) : ℕ :=
  let i := key / n
  let j := key % n
  let fee := fun v => if h.2.getD v false = e then 0 else 1
  orbitSize n h i j * (fee i + fee j)

def outsideFactor (n : ℕ) (h : Header) (key z : ℕ) (fixed value : Bool) : ℕ :=
  let weight := fun e => z ^ outsideCost n h key e
  if fixed then weight value else weight false + weight true

section Correctness

open scoped Classical

variable {n : ℕ} (b : Table.Sides n)

theorem onOrbit_iff {i j : Fin n} (ne : i ≠ j) (u v : Fin n) :
    onOrbit n (header b) i.val j.val u.val v.val = true ↔
      (orbitGraph (pairClass (Table.rep b.1) i j ne)).Adj u v := by
  simp only [onOrbit,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,
    List.mem_range,orbitPower_eq,Ne,Fin.val_inj]
  constructor
  · rintro ⟨diff,t,_,same⟩
    exact ⟨diff,((pairClass_eq_iff ne diff).mpr ⟨t,same⟩).symm⟩
  · rintro ⟨diff,eq⟩
    obtain ⟨t,same⟩ := (pairClass_eq_iff ne diff).mp eq.symm
    obtain ⟨r,lt,hi,hj⟩ := short_rotation (Table.rep b.1) i j t
    refine ⟨diff,r,lt,?_⟩
    rwa [hi,hj]

theorem orbitSize_eq {i j : Fin n} (ne : i ≠ j) :
    orbitSize n (header b) i.val j.val = size (pairClass (Table.rep b.1) i j ne) := by
  let G := orbitGraph (pairClass (Table.rep b.1) i j ne)
  have matrix : make n (onOrbit n (header b) i.val j.val) = board G := by
    apply make_eq
    intro u v
    exact Bool.eq_iff_iff.mpr ((onOrbit_iff b ne u v).trans decide_eq_true_iff.symm)
  rw [orbitSize,matrix,digits_eq,List.sum_ofFn,size_card]
  change (∑ i, G.degree i) / 2 = G.edgeFinset.card
  rw [G.sum_degrees_eq_twice_card_edges,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem fee_eq (s e : Bool) :
    (if s = e then 0 else 1) = endCost (e = true) s := by
  cases s <;> cases e <;> simp [endCost]

theorem outsideCost_eq (o : PairOrbit (Table.rep b.1)) (e : Bool) :
    outsideCost n (header b) (orbitCode o) e = orbitCost b.2 o (e = true) := by
  obtain ⟨i,j,lt,same,left,right⟩ := orbitCode_endpoints o
  simp only [outsideCost,left,right,orbitSize_eq b lt.ne,header_side,fee_eq]
  rw [← same,orbitCost_pair]

theorem outsideFactor_eq (o : PairOrbit (Table.rep b.1)) (z : ℕ) (fixed value : Bool) :
    (outsideFactor n (header b) (orbitCode o) z fixed value : ℤ) =
      factor (permits (if fixed then some value else none))
        (fun e => (z : ℤ)^orbitCost b.2 o e) := by
  cases fixed <;> cases value <;> simp [outsideFactor,outsideCost_eq,factor,permits]

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n i j u v key z : X → ℕ} {h : X → Header}
    {fixed value : X → Bool}

theorem onOrbit_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary)
    (hu : ComputableInPolyTime u src encUnary) (hv : ComputableInPolyTime v src encUnary) :
    ComputableInPolyTime (fun x => onOrbit (n x) (h x) (i x) (j x) (u x) (v x)) src encBool := by
  refine bool_and' (bool_not.comp (unary_beq hu hv)) ?_
  apply anyWithInput (range.comp (unary_mul' hn hn))
  have p := fst src encUnary
  have t := snd src encUnary
  have left := orbitPower_time (hn.comp p) (hh.comp p) t (hi.comp p)
  have right := orbitPower_time (hn.comp p) (hh.comp p) t (hj.comp p)
  exact bool_or' (bool_and' (unary_beq left (hu.comp p)) (unary_beq right (hv.comp p)))
    (bool_and' (unary_beq left (hv.comp p)) (unary_beq right (hu.comp p)))

theorem orbitSize_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hi : ComputableInPolyTime i src encUnary) (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => orbitSize (n x) (h x) (i x) (j x)) src encUnary := by
  apply unary_div' _ (const 2)
  apply unary_sum.comp
  apply digits_time hn
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  exact onOrbit_time (hn.comp p.fst') (hh.comp p.fst') (hi.comp p.fst') (hj.comp p.fst')
    p.snd' (snd _ encUnary)

theorem outsideCost_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hkey : ComputableInPolyTime key src encUnary)
    (hv : ComputableInPolyTime value src encBool) :
    ComputableInPolyTime (fun x => outsideCost (n x) (h x) (key x) (value x)) src encUnary := by
  have i := unary_div' hkey hn
  have j := unary_mod' hkey hn
  have sides := bitsToList.comp hh.snd'
  refine unary_mul' (orbitSize_time hn hh i j) (unary_add' ?_ ?_)
  · exact ite_decide (decide_eq' (listGetDWithInput sides i false) hv) (const 0) (const 1)
  · exact ite_decide (decide_eq' (listGetDWithInput sides j false) hv) (const 0) (const 1)

theorem outsideFactor_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hkey : ComputableInPolyTime key src encUnary)
    (hz : ComputableInPolyTime z src encNat) (hf : ComputableInPolyTime fixed src encBool)
    (hv : ComputableInPolyTime value src encBool) :
    ComputableInPolyTime (fun x => outsideFactor (n x) (h x) (key x) (z x) (fixed x) (value x))
      src encNat :=
  hf.ite (binary_pow' hz (outsideCost_time hn hh hkey hv))
    (binary_add' (binary_pow' hz (outsideCost_time hn hh hkey (const false)))
      (binary_pow' hz (outsideCost_time hn hh hkey (const true))))

end GraphCounting.Wilf.Degrees.Reserve.Machine
