module

public import GraphCounting.Wilf.DegreeWeightedOrbitCycles
public import GraphCounting.Wilf.DegreeNormalize
public import GraphCounting.Wilf.DegreeScalar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! # Fourier weights of the side tests

For a grid index j the inverse d-th power has index j times −d.
We sum these powers over the allowed degrees on the given side and
include one normalizing factor per cycle of the standard permutation.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Insertion.Cost Fourier.Machine

def gridTest (m : ℕ) (bits : List Bool) (s : Bool) (j : ℕ) : List ℕ :=
  baseCodec.total m bits.length fun d =>
    if bits.getD d false && decide (high bits.length d = s)
    then scalarPoint m (j * (Fourier.Machine.H m - d % Fourier.Machine.H m))
    else baseCodec.nat m 0

def gridFilter (m : ℕ) (bits : List Bool) (h : Header) (xs : List ℕ) : List ℕ :=
  cycleProduct m bits.length h fun i =>
    baseCodec.mul m (scalarNormal m) (gridTest m bits (h.2.getD i false) (xs.getD i 0))

theorem gridTest_eq (m : ℕ) (bits : List Bool) (s : Bool) (j : ZMod (Fourier.Machine.H m)) :
    gridTest m bits s j.val =
      baseCodec.encode m ((scalarGrid m).test (sideSet bits.length (allowedSet bits) s) j) := by
  rw [gridTest,Fourier.Grid.test,sideSet,allowedSet,Finset.filter_filter,Finset.sum_filter]
  apply baseCodec.total_eq
  intro d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getD_eq_getElem _ _ hd,List.getElem?_eq_getElem hd,
    Option.some.injEq]
  split
  · rw [scalarPoint_eq,Nat.cast_mul,ZMod.natCast_zmod_val,
      Nat.cast_sub (Nat.mod_lt _ (grid_prime m).out.pos).le,ZMod.natCast_self,ZMod.natCast_mod,
      zero_sub]
  · rw [baseCodec.nat_eq,Nat.cast_zero]

theorem gridFilter_eq {n : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)
    (b : Table.Sides n) (x : Table.GridAt (Fourier.Machine.H m) b) :
    gridFilter m bits (header b) (Table.cycleWord (Table.rep b.1) (fun c => (x c).val)) =
      baseCodec.encode m (filterWeight (scalarGrid m) (allowedSet bits) b.2 x) := by
  subst n
  rw [gridFilter,filterWeight]
  apply cycleProduct_eq m b
  intro i
  rw [scalarNormal_eq,header_side,Table.cycleWord,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]
  simp only [Function.comp_apply,gridTest_eq,baseCodec.mul_eq]

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {m j : X → ℕ} {bits : X → List Bool}
    {s : X → Bool} {h : X → Header} {xs : X → List ℕ}

theorem gridTest_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hs : ComputableInPolyTime s src encBool)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => gridTest (m x) (bits x) (s x) (j x)) src (encList encNat) := by
  have mask := bitsToList.comp hb
  apply baseCodec.total_poly hm mask.length_list'
  have x := fst src encUnary
  have d := snd src encUnary
  have h := grid_time.comp (hm.comp x)
  have index := unary_mul' (hj.comp x) (unary_sub' h (unary_mod' d h))
  have highSide := unary_lt' (unary_div' (unary_sub' (mask.length_list'.comp x) (const 1)) (const 2)) d
  have test := bool_and' (listGetDWithInput (mask.comp x) d false) (decide_eq' highSide (hs.comp x))
  exact test.ite (scalarPoint_time (hm.comp x) index) (baseCodec.nat_poly (hm.comp x) (const 0))

theorem gridFilter_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hx : ComputableInPolyTime xs src (encList encUnary)) :
    ComputableInPolyTime (fun x => gridFilter (m x) (bits x) (h x) (xs x)) src (encList encNat) := by
  apply cycleProduct_time hm (length_bits.comp hb) hh
  have x := fst src encUnary
  have i := snd src encUnary
  have side := listGetDWithInput ((bitsToList.comp hh.snd').comp x) i false
  exact baseCodec.mul_poly (hm.comp x) (scalarNormal_time (hm.comp x))
    (gridTest_time (hm.comp x) (hb.comp x) side (listGetDWithInput (hx.comp x) i 0))

end GraphCounting.Wilf.Degrees.Reserve.Machine
