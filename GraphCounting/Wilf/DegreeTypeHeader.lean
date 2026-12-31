module

public import GraphCounting.Wilf.DegreeSideWord
public import GraphCounting.Wilf.LocalDivisionVerifier
public import GraphCounting.Wilf.DegreeCycleBlocksTime

/-! # Type and side fields in a position code

The first field uses the multiplicity encoding of §10. The following
n bits assign a side at each vertex. Testing one step of the standard
permutation checks that they agree on each cycle.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip LocalDivision LocalDivision.Unrestricted Consecutive
open Membership.PartitionWord Turing.MultiTapeTM ComputableInPolyTime

abbrev headerWidth (n : ℕ) := width n + n

def decodeHeader (n : ℕ) (w : List Bool) : Header :=
  ((List.range n).map (nextLabel (pieces n (w.take (width n)))),w.drop (width n))

def validHeader (n : ℕ) (w : List Bool) : Bool :=
  let b := decodeHeader n w
  valid n (w.take (width n)) && sidesValid n b.1 b.2

section Time

variable {X : Type} {src : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}

theorem headerWidth_time : ComputableInPolyTime headerWidth encUnary encUnary :=
  unary_add' width_poly id'

theorem decodeHeader_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => decodeHeader (n x) (w x)) src encHeader := by
  have size := width_poly.comp hn
  exact (images_time (pieces_poly hn (bitsTakeWithInput hw size)) hn).prod
    (bitsDropWithInput hw size)

theorem validHeader_time (hn : ComputableInPolyTime n src encUnary)
    (hw : ComputableInPolyTime w src encBits) :
    ComputableInPolyTime (fun x => validHeader (n x) (w x)) src encBool := by
  have data := decodeHeader_time hn hw
  exact bool_and' (valid_poly hn (bitsTakeWithInput hw (width_poly.comp hn)))
    (sidesValid_time hn data.fst' data.snd')

end Time

noncomputable section

variable {n : ℕ}

def headerWord (b : Table.Sides n) : Word (headerWidth n) :=
  Fin.append (encode b.1.val b.1.property) (b.2 ∘ classOf (Table.rep b.1))

private theorem fields (u : Word (width n)) (v : Word n) :
    (List.ofFn (Fin.append u v)).take (width n) = List.ofFn u ∧
    (List.ofFn (Fin.append u v)).drop (width n) = List.ofFn v := by
  rw [List.ofFn_fin_append]
  exact ⟨by simpa only [List.length_ofFn] using
    (List.take_left (l₁ := List.ofFn u) (l₂ := List.ofFn v)),
    by simpa only [List.length_ofFn] using
      (List.drop_left (l₁ := List.ofFn u) (l₂ := List.ofFn v))⟩

theorem images_rep (s : Shape n) :
    (List.range n).map (nextLabel (lengths s)) =
      List.ofFn (fun i => (Table.rep s i).val) := by
  rw [Table.rep_eq,images_eq (lengths s) (lengths_size s)]

theorem decode_headerWord (b : Table.Sides n) :
    decodeHeader n (List.ofFn (headerWord b)) = header b := by
  rw [decodeHeader,headerWord,(fields _ _).1,(fields _ _).2,header]
  exact Prod.ext (images_rep b.1) rfl

theorem headerWord_inj : Function.Injective (headerWord (n := n)) := by
  intro b c eq
  apply header_inj
  rw [← decode_headerWord,eq,decode_headerWord]

theorem validHeader_iff (w : Word (headerWidth n)) :
    validHeader n (List.ofFn w) = true ↔ w ∈ Set.range headerWord := by
  constructor
  · obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) (width n) n).surjective w
    change validHeader n (List.ofFn (Fin.append u v)) = true → _
    simp only [validHeader,decodeHeader,(fields u v).1,(fields u v).2,Bool.and_eq_true]
    rintro ⟨hu,hv⟩
    let s : Shape n := ⟨value n (List.ofFn u),valid_iff.mp hu⟩
    have enc : encode s.val s.property = u := encode_decode hu
    have eq : pieces n (List.ofFn u) = lengths s := by rw [lengths,typeWord,enc]
    rw [eq,images_rep s] at hv
    obtain ⟨side,same⟩ := (sidesValid_iff (Table.rep s) _).mp hv
    refine ⟨⟨s,side⟩,?_⟩
    change Fin.append (encode s.val s.property) (side ∘ classOf (Table.rep s)) = Fin.append u v
    rw [enc,List.ofFn_injective same]
  · rintro ⟨b,rfl⟩
    rw [validHeader,decode_headerWord,Bool.and_eq_true]
    refine ⟨?_,(sidesValid_iff (Table.rep b.1) _).mpr ⟨b.2,rfl⟩⟩
    rw [headerWord,(fields _ _).1,valid_iff,decode_encode]
    exact b.1.property

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
