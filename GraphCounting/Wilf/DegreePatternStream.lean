module

public import GraphCounting.Wilf.DegreeColumnLettersCorrect
public import GraphCounting.Wilf.DegreeColumnLettersTime
public import GraphCounting.Wilf.DegreeOutsideKeys
public import GraphCounting.Wilf.DegreeTriangleTime

/-! # The same pattern word in the network and on the machine

Column keys supply the head and trailing bits, then one pair from
each remaining orbit supplies its bit. The padding is part of the
word used by the prefix tree, before any ranking takes place.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion.Strip Reflection.Machine Turing.MultiTapeTM ComputableInPolyTime

def stream (n a : ℕ) (h : Header) (G : Board) : List ℕ :=
  ((columnKeys n a h).flatMap (columnStream n a h G)) ++
    (outsideKeys n a h).map fun key => if outsideBit n G key then 1 else 0

def patternStream (n a : ℕ) (h : Header) (G : Board) : List ℕ :=
  let L := stream n a h G
  L ++ List.replicate (2*n.choose 2 + 1 - L.length) 0

section Time

variable {X : Type} {src : X ↪ List Bool} {n a : X → ℕ} {h : X → Header} {G : X → Board}

theorem stream_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => stream (n x) (a x) (h x) (G x)) src (encList encUnary) := by
  have p := fst src encUnary
  have key := snd src encUnary
  apply listAppend'
  · exact flatMapWithInput (columnKeys_time hn ha hh)
      (columnStream_time (hn.comp p) (ha.comp p) (hh.comp p) (hG.comp p) key)
  · exact mapWithInput (outsideKeys_time hn ha hh)
      ((outsideBit_time (hn.comp p) (hG.comp p) key).ite (const 1) (const 0))

theorem patternStream_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hG : ComputableInPolyTime G src encBoard) :
    ComputableInPolyTime (fun x => patternStream (n x) (a x) (h x) (G x)) src (encList encUnary) := by
  have body := stream_time hn ha hh hG
  have size := unary_add' (unary_mul' (const 2) (Binomial.length_time hn)) (const 1)
  exact listAppend' body (replicate (unary_sub' size body.length_list') (const 0))

end Time

noncomputable section

open scoped Classical

variable {n a : ℕ} (b : Table.Sides n) (ha : 0 < a) (R : Record b.2 a)

theorem stream_eq :
    stream n a (header b) (matrixOf R) =
      ((slotList b.2 ha).map (Insertion.Strip.read R.1)).map letterCode := by
  have cols : columnKeys n a (header b) =
      (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  have rest : outsideKeys n a (header b) =
      (orderedOutside b.2 a).map (fun o => orbitCode o.val) := by
    rw [outsideKeys_eq,orderedOutside,map_inKeyOrder]
  rw [stream,cols,rest,slotList,List.map_append,List.map_append,
    List.flatMap_map,List.map_flatMap,List.map_flatMap]
  apply congrArg₂ (· ++ ·)
  · apply congrArg ((orderedColumns b.2 ha).flatMap)
    funext c
    rw [columnStream_eq b ha R c,List.map_ofFn,List.map_ofFn]
    rfl
  · simp only [List.map_map,Function.comp_def,outsideBit_eq]
    rfl

theorem patternStream_eq :
    patternStream n a (header b) (matrixOf R) = (patternWord ha R.1).map letterCode := by
  simp only [patternStream,stream_eq b ha R,patternWord,List.map_append,
    List.map_replicate,List.length_map]
  rfl

end

end GraphCounting.Wilf.Degrees.Reserve.Machine
