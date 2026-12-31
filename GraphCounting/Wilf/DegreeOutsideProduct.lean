module

public import GraphCounting.Wilf.DegreeOutsideCount
public import GraphCounting.Wilf.DegreeOutsideKeys
public import GraphCounting.Wilf.DegreePatternCut
public import GraphCounting.Wilf.DegreeInputBlocks
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd

/-! # Outside factors at a numeric prefix

The suffix after the columns contains the decided outside bits,
possibly followed by padding. We visit only the orbit keys. Their
indices tell us which bits have been fixed by the cut.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip

def outsideProduct (n : ℕ) (h : Header) (keys : List ℕ) (z : ℕ) (u : List ℕ) : ℕ :=
  (keys.map fun key =>
    let i := keys.idxOf key
    outsideFactor n h key z (decide (i < u.length)) (decide (u.getD i 0 = 1))).prod

section Correctness

open scoped Classical

private theorem single_get {v i : ℕ} {u : List ℕ}
    (ok : agreesUpTo [v] (piece u 1 i)) (lt : i < u.length) :
    u.getD i 0 = v := by
  have eq := ok.piece_eq rfl
  have le : [v].length ≤ u.length - i := by simp; omega
  rw [piece,Nat.mul_one,List.take_of_length_le le] at eq
  have hit := congrArg (fun l : List ℕ => l[0]?) eq
  rw [List.getD_eq_getElem _ _ lt]
  simpa [List.getElem?_take,List.getElem?_drop,lt] using hit

theorem outsideEntry {n a : ℕ} (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (d : ℕ) (u : List ℕ)
    (len : u.length = d - (orderedColumns b.2 ha).length * (a+1)) (o : Outside b.2 a)
    (ok : agreesUpTo [if P.2 o then 1 else 0] (piece u 1 ((orderedOutside b.2 a).idxOf o))) :
    (if decide ((orderedOutside b.2 a).idxOf o < u.length) then
       some (decide (u.getD ((orderedOutside b.2 a).idxOf o) 0 = 1)) else none) =
      (wordCut ha P d).outside o := by
  have mem : o ∈ orderedOutside b.2 a := mem_inKeyOrder _ _
  simp only [wordCut,← len,List.mem_take_iff_idxOf_lt mem,decide_eq_true_eq]
  split
  next lt => rw [single_get ok lt]; by_cases e : P.2 o <;> simp [e]
  next => rfl

theorem outsideProduct_eq {n a : ℕ} (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (d z : ℕ) (u : List ℕ)
    (len : u.length = d - (orderedColumns b.2 ha).length * (a+1))
    (ok : ∀ o : Outside b.2 a, agreesUpTo [if P.2 o then 1 else 0]
      (piece u 1 ((orderedOutside b.2 a).idxOf o))) :
    (outsideProduct n (header b) (outsideKeys n a (header b)) z u : ℤ) =
      ∏ o : Outside b.2 a, factor (permits ((wordCut ha P d).outside o))
        (fun e => (z : ℤ)^orbitCost b.2 o.val e) := by
  let key := fun o : Outside b.2 a => orbitCode o.val
  have inj : Function.Injective key := orbitCode_injective.comp Subtype.val_injective
  have keys : outsideKeys n a (header b) = (orderedOutside b.2 a).map key := by
    rw [outsideKeys_eq,orderedOutside,map_inKeyOrder]
  have nd : (orderedOutside b.2 a).Nodup := by
    let _ := LinearOrder.lift' key inj
    exact sort_nodup _ _
  have all : (orderedOutside b.2 a).toFinset = univ := by
    ext o
    simp [orderedOutside]
  rw [outsideProduct,keys,List.map_map,← List.prod_toFinset _ nd,all,Nat.cast_prod]
  refine prod_congr rfl fun o _ => ?_
  simp only [Function.comp_apply,index_map inj]
  rw [outsideFactor_eq,outsideEntry b ha P d u len o (ok o)]

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

theorem outsideProduct_time {X : Type} {src : X ↪ List Bool}
    {n z : X → ℕ} {h : X → Header} {keys u : X → List ℕ}
    (hn : ComputableInPolyTime n src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hkeys : ComputableInPolyTime keys src (encList encUnary))
    (hz : ComputableInPolyTime z src encNat) (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => outsideProduct (n x) (h x) (keys x) (z x) (u x))
      src encNat := by
  apply binary_prod.comp
  apply mapWithInput hkeys
  have p := fst src encUnary
  have key := snd src encUnary
  have index := idxOfWithInput (hkeys.comp p) key
  have suffix := hu.comp p
  exact outsideFactor_time (hn.comp p) (hh.comp p) key (hz.comp p)
    (unary_lt' index suffix.length_list') (decide_eq' (listGetDWithInput suffix index 0) (const 1))

end GraphCounting.Wilf.Degrees.Reserve.Machine
