module

public import GraphCounting.Wilf.LocalDivisionVerifier
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.FinRange

/-! # Equal-width fields for a signed copy

The word has m consecutive fields with the same bound d. Saturating at d
is safe because d is outside the valid range. Thus decoding and checking
a description also checks any unused high bits.
-/

@[expose] public section

namespace GraphCounting.Wilf.LocalDivision.Fields

open Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

variable {m d : ℕ}

abbrev width (m d : ℕ) := m * d.size

def fields (m d : ℕ) : Word (width m d) ≃ (Fin m → Fin (2 ^ d.size)) :=
  blocksEquiv.trans (Equiv.piCongrRight fun _ => equivFin d.size)

def read (m d : ℕ) (w : List Bool) :=
  (List.range m).map fun i => boundedBinaryValue d (listRow d.size i w).reverse

theorem read_eq (w : Word (width m d)) :
    read m d (List.ofFn w) = List.ofFn (fun i => min d (fields m d w i).val) := by
  rw [read, List.ofFn_eq_map (f := fun i => min d (fields m d w i).val), ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, listRow_eq_ofFn _ i, ofList_ofFn,
    boundedBinaryValue_eq, binaryValue_reverse_ofFn]
  rfl

/-- The source list must have the exact length and all fields in range. -/
structure Record (m d : ℕ) where
  items : List ℕ
  length : items.length = m
  fits : ∀ a ∈ items, a < d

namespace Record

variable (q : Record m d)

def item (i : Fin m) := q.items.get (Fin.cast q.length.symm i)

theorem item_lt (i : Fin m) : q.item i < d := q.fits _ (List.get_mem ..)

theorem items_eq : List.ofFn q.item = q.items := by
  rw [← List.ofFn_get q.items, List.ofFn_congr q.length q.items.get]
  rfl

def pack : Word (width m d) :=
  (fields m d).symm fun i => ⟨q.item i, (q.item_lt i).trans (Nat.lt_size_self d)⟩

theorem pack_read (w : Word (width m d)) :
    read m d (List.ofFn w) = q.items ↔ w = q.pack := by
  rw [read_eq, ← q.items_eq, List.ofFn_injective.eq_iff, ← (fields m d).injective.eq_iff,
    pack, Equiv.apply_symm_apply]
  constructor
  · intro e
    funext i
    apply Fin.ext
    have h : min d (fields m d w i).val = q.item i := congrFun e i
    have := q.item_lt i
    change (fields m d w i).val = q.item i
    omega
  · intro e
    rw [e]
    funext i
    exact min_eq_right (q.item_lt i).le

theorem read_pack : read m d (List.ofFn q.pack) = q.items :=
  (q.pack_read _).mpr rfl

end Record

variable {X : Type} {src : X ↪ List Bool} {m d : X → ℕ} {w : X → List Bool}

theorem width_poly (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary) :
    ComputableInPolyTime (fun x => width (m x) (d x)) src encUnary :=
  unary_mul' hm (binary_size.comp (unary_to_binary.comp hd))

theorem read_poly (hm : ComputableInPolyTime m src encUnary)
    (hd : ComputableInPolyTime d src encUnary) (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => read (m x) (d x) (w x)) src (encList encUnary) := by
  unfold read
  apply mapWithInput (range.comp hm)
  have x := fst src encUnary
  have size := binary_size.comp (unary_to_binary.comp (hd.comp x))
  exact bitsBoundedBinaryValueWithInput (hd.comp x)
    (bitsReverse.comp (bitsRowWithInput size (snd src encUnary) (hw.comp x)))

end GraphCounting.Wilf.LocalDivision.Fields
