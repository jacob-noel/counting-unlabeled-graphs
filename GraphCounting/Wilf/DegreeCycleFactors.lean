module

public import GraphCounting.Wilf.DegreeRowFactors
public import GraphCounting.Wilf.DegreeDoubleGridCycles
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

/-! # Computing a joined cycle in §11.3

For a fixed mark the row tuple contributes a product with a single
outside correction. For a free cycle the grid selects one degree at
a time. Once selected, that degree determines the cost exponent.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Fourier.Machine LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def cycleSeries (m : ℕ) (ys : List ℕ) (r : ℕ) (v : Word) : Word :=
  codec.mul m (markedCorrection m v) (codec.prod m (ys.map (markedFactor m r v)))

def degreeSeries (m : ℕ) (ys : List ℕ) (r s : ℕ) : Word :=
  mean m fun i => codec.mul m (inversePower m i s)
    (cycleSeries m ys r (codec.mul m (point m i) (codec.pow m (variableZ m) r)))

def joinedSeries (m : ℕ) (bits : List Bool) (ys : List ℕ) (r : ℕ) (u : Word) : Word :=
  codec.total m bits.length fun s =>
    if bits.getD s false then
      codec.mul m (degreeSeries m ys r s) (codec.pow m u (r * min s (bits.length-1-s)))
    else codec.nat m 0

section Correctness

variable {n : ℕ} (m : ℕ) (y : Tuple n (ZMod (Fourier.Machine.H m))) {r : ℕ}

theorem cycleSeries_eq (hr : 0 < r) (x : Value m) :
    cycleSeries m ((List.ofFn y).map ZMod.val) r (enc m (x * Fourier.Machine.z m ^ r)) =
      enc m (Coloring.series (g m) (Fourier.Machine.z m) y r x) := by
  let v := x * Fourier.Machine.z m ^ r
  have nil : v ^ (Fourier.Machine.D m + 1) = 0 := by
    unfold v
    rw [mul_pow,nil_power m hr,mul_zero]
  have factors : ((List.ofFn y).map ZMod.val).map (markedFactor m r (enc m v)) =
      (List.ofFn fun i => Fourier.rowFactor (g m) r v (y i)).map (codec.encode m) := by
    simp only [List.map_ofFn,Function.comp_def,markedFactor_cast m r nil,ZMod.natCast_zmod_val]
  rw [cycleSeries,factors,markedCorrection_eq m nil,codec.prod_eq,List.prod_ofFn,codec.mul_eq]
  rfl

theorem degreeSeries_eq (hr : 0 < r) (s : ℕ) :
    degreeSeries m ((List.ofFn y).map ZMod.val) r s =
      enc m (Cost.weight (g m) y (Fourier.Machine.z m) r s) := by
  apply mean_eq
  intro i
  rw [inversePower_eq,point_eq,variableZ_eq,codec.pow_eq,codec.mul_eq,
    cycleSeries_eq m y hr,codec.mul_eq]
  simp only [Fourier.Grid.test,Finset.sum_singleton,mul_one]

/-- The mask determines the range of the degree sum. The tuple length
is independent of it. In §10.2 the cost marker is one, and the mask
can extend all the way through D. -/
theorem joinedSeries_eq {p : ℕ} (bits : List Bool) (len : bits.length = p)
    (hr : 0 < r) (u : Value m) :
    joinedSeries m bits ((List.ofFn y).map ZMod.val) r (enc m u) =
      enc m (∑ s ∈ allowedSet bits,
        Cost.weight (g m) y (Fourier.Machine.z m) r s * u ^ (r * min s (p-1-s))) := by
  subst p
  rw [joinedSeries,allowedSet,Finset.sum_filter]
  apply codec.total_eq
  intro s hs
  simp only [List.getD_eq_getElem _ _ hs,List.getElem?_eq_getElem hs,Option.some.injEq,
    degreeSeries_eq m y hr,codec.pow_eq,codec.mul_eq,codec.nat_eq,Nat.cast_zero]
  split <;> rfl

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m r s : X → ℕ} {ys : X → List ℕ}
    {bits : X → List Bool} {u v : X → Word}

theorem cycleSeries_time (hm : ComputableInPolyTime m src encUnary)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary) (hv : ComputableInPolyTime v src encWord) :
    ComputableInPolyTime (fun x => cycleSeries (m x) (ys x) (r x) (v x)) src encWord := by
  apply codec.mul_poly hm (markedCorrection_time hm hv)
  apply codec.prod_poly hm
  apply mapWithInput hy
  have x := fst src encUnary
  exact markedFactor_time (hm.comp x) (hr.comp x) (hv.comp x) (snd _ _)

theorem degreeSeries_time (hm : ComputableInPolyTime m src encUnary)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary) (hs : ComputableInPolyTime s src encUnary) :
    ComputableInPolyTime (fun x => degreeSeries (m x) (ys x) (r x) (s x)) src encWord := by
  apply mean_time hm
  have x := fst src encUnary
  have i := snd src encUnary
  have z := codec.pow_poly hm (variableZ_time.comp hm) hr
  exact codec.mul_poly (hm.comp x) (inversePower_time (hm.comp x) i (hs.comp x))
    (cycleSeries_time (hm.comp x) (hy.comp x) (hr.comp x)
      (codec.mul_poly (hm.comp x) (point_time (hm.comp x) i) (z.comp x)))

theorem joinedSeries_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hr : ComputableInPolyTime r src encUnary) (hu : ComputableInPolyTime u src encWord) :
    ComputableInPolyTime (fun x => joinedSeries (m x) (bits x) (ys x) (r x) (u x)) src encWord := by
  have n := length_bits.comp hb
  apply codec.total_poly hm n
  have x := fst src encUnary
  have s := snd src encUnary
  have cost := unary_mul' (hr.comp x) (unary_min' s (unary_sub' (unary_sub' (n.comp x) (const 1)) s))
  exact (listGetDWithInput (bitsToList.comp (hb.comp x)) s false).ite
    (codec.mul_poly (hm.comp x) (degreeSeries_time (hm.comp x) (hy.comp x) (hr.comp x) s)
      (codec.pow_poly (hm.comp x) (hu.comp x) cost))
    (codec.nat_poly (hm.comp x) (const 0))

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
