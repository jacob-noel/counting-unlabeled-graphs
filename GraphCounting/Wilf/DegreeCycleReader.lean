module

public import GraphCounting.Wilf.DegreeCycleTerm
public import GraphCounting.Wilf.DegreeTypeReader
public import GraphCounting.Wilf.DegreeJoinScore

/-! # From partial cycle products to the projected edge

Use the same permutation at all prefixes. The side and point of a
visited cycle are read from the prefix itself. The side bits in the
header play no role, so a fixed all-low header suffices.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Fourier.Machine LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def cyclePoint (m : ℕ) (bits : List Bool) (h : Header) (ys w : List ℕ) (u v : Word) :=
  codec.mul m (rowKernel m bits.length ys)
    (seriesCycleProduct m bits.length h (cycleTerm m bits h ys w u v))

def cycleResidue (m k : ℕ) (bits : List Bool) (h : Header) (ys w : List ℕ) :=
  let n := bits.length
  let q := Fourier.Machine.H m
  if pairConsistent n q h w then
    let value := windowMean m (cycleOffset n q h w) (n*k) (cyclePoint m bits h ys w)
    scaledResidue m n h (baseCodec.sum m value)
  else 0

section Time

variable {X : Type} {src : X ↪ List Bool} {m k : X → ℕ} {bits : X → List Bool}
    {h : X → Header} {ys w : X → List ℕ} {u v : X → Word}

theorem cyclePoint_time (hm : ComputableInPolyTime m src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary))
    (hu : ComputableInPolyTime u src encWord) (hv : ComputableInPolyTime v src encWord) :
    ComputableInPolyTime (fun x => cyclePoint (m x) (bits x) (h x) (ys x) (w x) (u x) (v x))
      src encWord := by
  have n := length_bits.comp hb
  refine codec.mul_poly hm (rowKernel_time hm n hy) (seriesCycleProduct_time hm n hh ?_)
  have x := fst src encUnary
  exact cycleTerm_time (hm.comp x) (hb.comp x) (hh.comp x) (hy.comp x) (hw.comp x)
    (hu.comp x) (hv.comp x) (snd _ _)

theorem cycleResidue_time (hm : ComputableInPolyTime m src encUnary)
    (hk : ComputableInPolyTime k src encUnary)
    (hb : ComputableInPolyTime bits src encBits) (hh : ComputableInPolyTime h src encHeader)
    (hy : ComputableInPolyTime ys src (encList encUnary))
    (hw : ComputableInPolyTime w src (encList encUnary)) :
    ComputableInPolyTime (fun x => cycleResidue (m x) (k x) (bits x) (h x) (ys x) (w x))
      src encNat := by
  have n := length_bits.comp hb
  have q := grid_time.comp hm
  refine (pairConsistent_time n q hh hw).ite
    (scaledResidue_time hm n hh (baseCodec.sum_poly hm ?_)) (const 0)
  apply windowMean_time hm (cycleOffset_time n q hh hw) (unary_mul' n hk)
  have x := fst src (encProd encWord encWord)
  have uv := snd src (encProd encWord encWord)
  exact cyclePoint_time (hm.comp x) (hb.comp x) (hh.comp x) (hy.comp x) (hw.comp x) uv.fst' uv.snd'

end Time

open scoped Classical

variable {n : ℕ} (m : ℕ) (bits : List Bool) (len : bits.length = n)
    (b : Table.Sides n) (y : Tuple n (ZMod (Fourier.Machine.H m)))

include len

theorem cyclePoint_eq (side : Cycles (Table.rep b.1) → Bool)
    (x : Table.GridAt (Fourier.Machine.H m) b) (d : ℕ) (u v : Value m) :
    cyclePoint m bits (header b) (rowTuple y) (cycleDigits side x d) (enc m u) (enc m v) =
      enc m (Cost.cycleValue (g m) y (Fourier.Machine.z m) (allowedSet bits)
        (Table.chosen (Table.rep b.1) d) side x u v) := by
  rw [cyclePoint,len,rowTuple,rowKernel_eq,Cost.cycleValue,← codec.mul_eq]
  apply congrArg (codec.mul m _)
  exact seriesCycleProduct_eq m b _ _ (cycleTerm_eq m bits len b y side x d u v)

theorem cycleResidue_eq (k : ℕ) (same : N m = n) (pos : 0 < n)
    (w : List (Bool × ZMod (Fourier.Machine.H m))) :
    cycleResidue m k bits (header b) (rowTuple y) (w.map (pairDigit (Fourier.Machine.H m))) =
      (Fourier.project n.factorial (Fourier.Machine.H m)
        ((Table.cycleTree pos (Fourier.Machine.H m)).value
          (Table.row k (allowedSet bits) (same ▸ large m)) (b.1,y) w)).val := by
  subst same
  have wide : Fourier.degreeCap (N m) < Fourier.Machine.H m :=
    (Nat.le_add_right _ _).trans_lt (Fourier.Machine.wide m)
  have hs : ∀ s ∈ allowedSet bits, s < N m := fun _ e => (Ready.lt e).trans_eq len
  dsimp only [cycleResidue]
  rw [len]
  split
  next good =>
    obtain ⟨f,e⟩ := (pairConsistent_map_iff b w).mp good
    let side := fun c => (f c).1
    let x := fun c => (f c).2
    rw [← e,Table.cycleTree_cut pos b.1 y k _ _ wide hs side x w.length,
      show ((Table.cycleWord (Table.rep b.1) f).take w.length).map
        (pairDigit (Fourier.Machine.H m)) = cycleDigits side x w.length from rfl,
      cycleOffset_eq b side x w.length,
      windowMean_eq _ _ _ _ _ (cyclePoint_eq m bits len b y side x w.length),base_sum,
      scaledResidue_eq]
  next bad =>
    rw [Table.cycleTree_zero pos b.1 y k _ _ w (mt (pairConsistent_map_iff b w).mpr bad)]
    simp

end GraphCounting.Wilf.Degrees.Reserve.Machine
