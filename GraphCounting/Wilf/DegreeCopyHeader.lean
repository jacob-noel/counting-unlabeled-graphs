module

public import GraphCounting.Wilf.DegreeCycleCopies
public import GraphCounting.Wilf.DegreeTypeHeader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Header fields of signed copies

The cycle join stores its sides in the pair prefix, so its header has
only the type and a zero side vector. The last join fixes no type and
uses zeros throughout the header.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode

open Insertion.Strip LocalDivision.Unrestricted
open Turing.MultiTapeTM ComputableInPolyTime

def checkHead (n : ℕ) (w : List Bool) : Bool :=
  decide (w.length = headerWidth n) && validHeader n w

def checkBlank (n : ℕ) (w : List Bool) : Bool :=
  checkHead n w && decide ((decodeHeader n w).2 = List.replicate n false)

def nullHead (n : ℕ) := List.replicate (headerWidth n) false

theorem nullHead_length (n : ℕ) : (nullHead n).length = headerWidth n :=
  List.length_replicate

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}

theorem checkHead_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => checkHead (n x) (w x)) src encBool :=
  bool_and' (decide_eq' (length_bits.comp hw) (headerWidth_time.comp hn)) (validHeader_time hn hw)

theorem checkBlank_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => checkBlank (n x) (w x)) src encBool :=
  bool_and' (checkHead_time hn hw)
    (decide_eq' (decodeHeader_time hn hw).snd' ((bitsReplicate false).comp hn))

theorem nullHead_time (hn : ComputableInPolyTime n src encUnary) :
    ComputableInPolyTime (fun x => nullHead (n x)) src encBits :=
  (bitsReplicate false).comp (headerWidth_time.comp hn)

end Time

noncomputable section

variable {n : ℕ}

def headBits (b : Table.Sides n) := List.ofFn (headerWord b)

theorem headBits_length (b : Table.Sides n) : (headBits b).length = headerWidth n :=
  List.length_ofFn

theorem headBits_injective : Function.Injective (headBits (n := n)) :=
  fun _ _ e => headerWord_inj (List.ofFn_injective e)

theorem decode_headBits (b : Table.Sides n) :
    decodeHeader n (headBits b) = header b :=
  decode_headerWord b

private theorem of_length {k : ℕ} (w : List Bool) (len : w.length = k) :
    ∃ u : Fin k → Bool, List.ofFn u = w := by
  subst k
  exact ⟨w.get,List.ofFn_get w⟩

theorem checkHead_iff (n : ℕ) (w : List Bool) :
    checkHead n w = true ↔ ∃ b : Table.Sides n, headBits b = w := by
  rw [checkHead,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨len,good⟩
    obtain ⟨u,rfl⟩ := of_length w len
    obtain ⟨b,rfl⟩ := (validHeader_iff u).mp good
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨headBits_length b,(validHeader_iff _).mpr ⟨b,rfl⟩⟩

private theorem blank_side (s : Shape n) :
    (header (CycleJoin.blank s)).2 = List.replicate n false := by
  change List.ofFn (fun _ : Fin n => false) = _
  exact List.ext_getElem (by simp) fun _ _ _ => by simp

theorem checkBlank_iff (n : ℕ) (w : List Bool) :
    checkBlank n w = true ↔ ∃ s : Shape n, headBits (CycleJoin.blank s) = w := by
  rw [checkBlank,Bool.and_eq_true,checkHead_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨s,b⟩,rfl⟩,e⟩
    rw [decode_headBits,← blank_side s] at e
    have eq : b = fun _ => false := Table.cycleWord_injective (Table.rep s) e
    subst b
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨⟨_,rfl⟩,by rw [decode_headBits,blank_side]⟩

end

end GraphCounting.Wilf.Degrees.Reserve.Machine.CopyCode
