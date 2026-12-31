module

public import GraphCounting.Wilf.DegreeWeightedColumn

/-! # All weighted strip factors at a numeric cut

Each key fixes a row block, the label at the other end of its edges,
and the slice of the pattern word observed at that column.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def weightedColumns (m n a : ℕ) (h : Header) (u : List ℕ) (w : ℕ → ℕ → Bool → List ℕ) :=
  let keys := columnKeys n a h
  baseCodec.prod m (keys.map fun key =>
    let B := keyBlock n a h key
    WeightedColumn.value m a B.1 (fun i => w (B.2.getD i 0) (key % n))
      (piece u (a+1) (keys.idxOf key)))

section Correctness

open scoped Classical

theorem weightedColumns_eq {n a : ℕ} (m : ℕ) (b : Table.Sides n) (ha : 0 < a)
    (P : Pattern b.2 a) (u : List ℕ)
    (ok : ∀ c : AllColumns b.2 a,
      agreesUpTo ((List.ofFn (Insertion.Strip.letters (P.1 c.1 c.2))).map letterCode)
        (piece u (a+1) ((orderedColumns b.2 ha).idxOf c)))
    (w : ℕ → ℕ → Bool → List ℕ) (W : PairOrbit (Table.rep b.1) → Prop → Scalar m)
    (hw : ∀ (i j : Fin n) (ne : i ≠ j) (e : Bool),
      w i.val j.val e = baseCodec.encode m (W (pairClass (Table.rep b.1) i j ne) (e = true))) :
    weightedColumns m n a (header b) u w = baseCodec.encode m
      (∏ c : AllColumns b.2 a, columnValue c.1.1 ((wordCut ha P u.length).columns c)
        (fun i => W (cellOrbit (c,i)))) := by
  have keys : columnKeys n a (header b) = (orderedColumns b.2 ha).map (columnKey ha) := by
    rw [columnKeys_eq b ha,orderedColumns,map_inKeyOrder]
  have nd : (orderedColumns b.2 ha).Nodup := by
    let _ := LinearOrder.lift' _ (columnKey_injective (side := b.2) ha)
    exact sort_nodup _ _
  have all : (orderedColumns b.2 ha).toFinset = univ := by
    ext c
    simp [orderedColumns]
  rw [← all,List.prod_toFinset _ nd,← baseCodec.prod_eq]
  simp only [weightedColumns,keys,List.map_map]
  apply congrArg (baseCodec.prod m)
  apply List.map_congr_left
  intro c _
  have cut := (ok c).piece_eq (by rw [List.length_map,List.length_ofFn])
  simp only [Function.comp_apply,keyBlock_eq b ha,columnKey_mod,
    index_map (columnKey_injective (side := b.2) ha),cut]
  apply WeightedColumn.value_eq c.1.1 _ (fun i => W (cellOrbit (c,i))) _ (P.1 c.1 c.2)
    (u.length - (orderedColumns b.2 ha).idxOf c * (a+1))
  intro i e
  rw [rowLabel]
  exact hw _ _ (cells_ne c.1 c.2 i) e

end Correctness

theorem weightedColumns_time {X : Type} {src : X ↪ List Bool} {m n a : X → ℕ}
    {h : X → Header} {u : X → List ℕ} {w : X → ℕ → ℕ → Bool → List ℕ}
    (hm : ComputableInPolyTime m src encUnary)
    (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary)
    (hh : ComputableInPolyTime h src encHeader)
    (hu : ComputableInPolyTime u src (encList encUnary))
    (hw : ComputableInPolyTime (fun y : X × ℕ × ℕ × Bool => w y.1 y.2.1 y.2.2.1 y.2.2.2)
      (encProd src (encProd encUnary (encProd encUnary encBool))) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedColumns (m x) (n x) (a x) (h x) (u x) (w x))
      src (encList encNat) := by
  have keys := columnKeys_time hn ha hh
  apply baseCodec.prod_poly hm
  apply mapWithInput keys
  have p := fst src encUnary
  have key := snd src encUnary
  have block := keyBlock_time (hn.comp p) (ha.comp p) (hh.comp p) key
  have width := unary_add' (ha.comp p) (const 1)
  have start := unary_mul' (idxOfWithInput (keys.comp p) key) width
  refine WeightedColumn.value_time (hm.comp p) (ha.comp p) block.fst' ?_
    (listTakeWithInput (listDropWithInput (hu.comp p) start) width)
  have q := fst (encProd src encUnary) (encProd encUnary encBool)
  have args := snd (encProd src encUnary) (encProd encUnary encBool)
  have row := listGetDWithInput (block.snd'.comp q) args.fst' 0
  have col := unary_mod' q.snd' (hn.comp q.fst')
  exact hw.comp (q.fst'.prod (row.prod (col.prod args.snd')))

end GraphCounting.Wilf.Degrees.Reserve.Machine
