module

public import GraphCounting.Wilf.DegreeColumnCountTime
public import GraphCounting.Wilf.DegreeColumnLettersTime
public import GraphCounting.Wilf.DegreeInputBlocks
public import GraphCounting.Wilf.DegreePatternCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Product of the cost factors for the strip columns

The position of a column key determines its slice of the proposed
prefix. Its row block and column label determine whether the two
sides differ. An empty slice contributes the full column factor.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion.Strip Turing.MultiTapeTM ComputableInPolyTime

def columnProduct (n a : ℕ) (h : Header) (keys : List ℕ) (z : ℕ) (u : List ℕ) : ℕ :=
  (keys.map fun key =>
    let mixed := decide ((keyBlock n a h key).1 ≠ h.2.getD (key % n) false)
    columnFactor a mixed z (piece u (a+1) (keys.idxOf key))).prod

section Correctness

open scoped Classical

theorem columnProduct_eq {n a : ℕ} (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (z : ℕ) (u : List ℕ)
    (ok : ∀ c : AllColumns b.2 a,
      agreesUpTo ((List.ofFn (Insertion.Strip.letters (P.1 c.1 c.2))).map letterCode)
        (piece u (a+1) ((orderedColumns b.2 ha).idxOf c))) :
    (columnProduct n a (header b) (columnKeys n a (header b)) z u : ℤ) =
      ∏ c : AllColumns b.2 a, countColumn ⟨0,ha⟩ c.1.1 ((wordCut ha P u.length).columns c)
        (fun i e => (z : ℤ)^orbitCost b.2 (cellOrbit (c,i)) e) := by
  have keys : columnKeys n a (header b) = (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  have nd : (orderedColumns b.2 ha).Nodup := by
    let _ := LinearOrder.lift' _ (columnKey_injective (side := b.2) ha)
    exact sort_nodup _ _
  have all : (orderedColumns b.2 ha).toFinset = univ := by
    ext c
    simp [orderedColumns]
  rw [columnProduct,keys,List.map_map,← List.prod_toFinset _ nd,all,Nat.cast_prod]
  refine prod_congr rfl fun c _ => ?_
  have cut := (ok c).piece_eq (by rw [List.length_map,List.length_ofFn])
  simp only [Function.comp_apply,keyBlock_eq b ha,columnKey_mod,header_side,
    index_map (columnKey_injective (side := b.2) ha),cut]
  exact columnFactor_eq c (P.1 c.1 c.2) _ ⟨0,ha⟩ z

end Correctness

variable {X : Type} {src : X ↪ List Bool} {n a z : X → ℕ}
    {h : X → Header} {keys u : X → List ℕ}

theorem columnProduct_time (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary) (hh : ComputableInPolyTime h src encHeader)
    (hkeys : ComputableInPolyTime keys src (encList encUnary))
    (hz : ComputableInPolyTime z src encNat) (hu : ComputableInPolyTime u src (encList encUnary)) :
    ComputableInPolyTime (fun x => columnProduct (n x) (a x) (h x) (keys x) (z x) (u x))
      src encNat := by
  apply binary_prod.comp
  apply mapWithInput hkeys
  have p := fst src encUnary
  have key := snd src encUnary
  have block := keyBlock_time (hn.comp p) (ha.comp p) (hh.comp p) key
  have side := listGetDWithInput ((bitsToList.comp hh.snd').comp p) (unary_mod' key (hn.comp p)) false
  have width := unary_add' (ha.comp p) (const 1)
  have start := unary_mul' (idxOfWithInput (hkeys.comp p) key) width
  exact columnFactor_time (ha.comp p) (decide_ne block.fst' side) (hz.comp p)
    (listTakeWithInput (listDropWithInput (hu.comp p) start) width)

end GraphCounting.Wilf.Degrees.Reserve.Machine
