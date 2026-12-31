module

public import GraphCounting.Wilf.DegreeCycleFactors
public import GraphCounting.Wilf.DegreeCycleOffset

/-! # One factor of the partial cycle join

A visited cycle has a specified side and a grid point, with the same
filter as in the row split. For all other cycles sum over the allowed
degrees, retaining their individual costs.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def sideFilter (m : ℕ) (bits : List Bool) (s : Bool) (j : ℕ) :=
  (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant m
    (baseCodec.mul m (scalarNormal m) (gridTest m bits s j))

def cycleTerm (m : ℕ) (bits : List Bool) (h : Header) (ys w : List ℕ)
    (u v : Word) (i : ℕ) :=
  let r := gridLength bits.length h i
  let p := pairAt bits.length (Fourier.Machine.H m) h w i
  if p.1 then
    codec.mul m (cycleSeries m ys r (costMark m r p.2.1 p.2.2 u v))
      (sideFilter m bits p.2.1 p.2.2)
  else joinedSeries m bits ys r u

section Correctness

open scoped Classical

variable {n : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)

include len

theorem sideFilter_eq (s : Bool) (j : ZMod (Fourier.Machine.H m)) :
    sideFilter m bits s j.val =
      enc m ((g m).normal * (g m).test (Cost.sideSet n (allowedSet bits) s) j) := by
  rw [sideFilter,gridTest_eq,len,scalarNormal_eq,baseCodec.mul_eq]
  let f : Scalar m →+* Value m := AdjoinRoot.of _
  have lift : (g m).normal * (g m).test (Cost.sideSet n (allowedSet bits) s) j =
      f ((scalarGrid m).normal * (scalarGrid m).test (Cost.sideSet n (allowedSet bits) s) j) := by
    rw [map_mul,Fourier.Grid.test,Fourier.Grid.test,map_sum]
    rfl
  rw [lift]
  exact (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant_eq m _

theorem cycleTerm_eq (b : Table.Sides n) (y : Tuple n (ZMod (Fourier.Machine.H m)))
    (side : Cycles (Table.rep b.1) → Bool) (x : Table.GridAt (Fourier.Machine.H m) b)
    (d : ℕ) (u v : Value m) (i : Fin n) :
    cycleTerm m bits (header b) ((List.ofFn y).map ZMod.val) (cycleDigits side x d)
        (enc m u) (enc m v) i.val =
      enc m (Cost.cycleFactor (g m) y (Fourier.Machine.z m) (allowedSet bits)
        (Table.chosen (Table.rep b.1) d) side x (classOf (Table.rep b.1) i) u v) := by
  have read := pairAt_eq b side x d i
  dsimp only [cycleTerm,cycleDigits,Cost.cycleFactor]
  rw [len,gridLength_eq]
  by_cases mem : classOf (Table.rep b.1) i ∈ Table.chosen (Table.rep b.1) d
  · rw [ite_eq_left (read.1.mpr mem),ite_eq_left mem,read.2 mem,costMark_eq,cycleSeries_eq _ _ (cycleLen_pos _) _,sideFilter_eq m bits len,
      codec.mul_eq]
    rfl
  · rw [ite_eq_right (mt read.1.mp mem),ite_eq_right mem]
    exact joinedSeries_eq m y bits len (cycleLen_pos _) u

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m i j : X → ℕ} {s : X → Bool}
    {h : X → Header} {ys w : X → List ℕ} {bits : X → List Bool} {u v : X → Word}

theorem sideFilter_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hs : ComputableInPolyTime s src encBool)
    (hj : ComputableInPolyTime j src encUnary) :
    ComputableInPolyTime (fun x => sideFilter (m x) (bits x) (s x) (j x)) src encWord :=
  (Fourier.truncation baseCodec Fourier.Machine.degree_time).constant_poly.comp
    (hm.prod (baseCodec.mul_poly hm (scalarNormal_time hm) (gridTest_time hm hb hs hj)))

theorem cycleTerm_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime ys src (encList encUnary)) (hw : ComputableInPolyTime w src (encList encUnary))
    (hu : ComputableInPolyTime u src encWord) (hv : ComputableInPolyTime v src encWord)
    (hi : ComputableInPolyTime i src encUnary) :
    ComputableInPolyTime (fun x => cycleTerm (m x) (bits x) (h x) (ys x) (w x) (u x) (v x) (i x))
      src encWord := by
  have n := length_bits.comp hb
  have r := gridLength_time n hh hi
  have p := pairAt_time n (grid_time.comp hm) hh hw hi
  have mark := costMark_time hm r p.snd'.fst' p.snd'.snd' hu hv
  exact p.fst'.ite (codec.mul_poly hm (cycleSeries_time hm hy r mark)
    (sideFilter_time hm hb p.snd'.fst' p.snd'.snd')) (joinedSeries_time hm hb hy r hu)

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
