module

public import GraphCounting.Wilf.DegreeWeightedFixed
public import GraphCounting.Wilf.DegreeWeightedRowsTime
public import GraphCounting.Wilf.DegreeWeightStars
public import GraphCounting.Wilf.DegreeWeightStripsTime
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.GetD

/-! # Evaluating one pattern with partially assigned grid points

The labels of the rows determine which cycle weights to use. The
integer strip scan supplies the base marks and the number of stars.
For each possible assignment count we convert marks back to a degree
before reading the weight. The remaining cycles contribute once each.
-/

@[expose] public section
noncomputable section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Finset Insertion Insertion.Strip Reflection.Machine Fourier.Machine
open Turing.MultiTapeTM ComputableInPolyTime

def weightedTests (n : ℕ) (labels : List ℕ) (s : StripData) (f : ℕ → ℕ → List ℕ) :=
  (List.range s.2.length).map fun i =>
    let row := s.2.getD i (false,0)
    (List.range (s.1.length+1)).map fun j =>
      f (labels.getD i 0) (Cost.charge n row.1 (row.2+j))

def weightedStrip (m n : ℕ) (h : Header) (G : Board) (f : ℕ → ℕ → List ℕ) (B : RowBlock) :=
  let s := stripInput n h G B
  WeightedRows.count m s.1.length (weightedTests n B.2 s f)

def weightedValue (m n a : ℕ) (h : Header) (G : Board) (f : ℕ → ℕ → List ℕ) : List ℕ :=
  let blocks := rowBlocks n a h
  baseCodec.mul m (baseCodec.prod m (blocks.map (weightedStrip m n h G f)))
    (weightedFixed m n h G blocks f)

section Correctness

open scoped Classical

private theorem weightedTests_get (n : ℕ) (labels : List ℕ) (s : StripData)
    (f : ℕ → ℕ → List ℕ) {i j : ℕ} (hi : i < s.2.length) (hj : j ≤ s.1.length) :
    ((weightedTests n labels s f).getD i []).getD j [] =
      f (labels.getD i 0) (Cost.charge n (s.2.getD i (false,0)).1 ((s.2.getD i (false,0)).2+j)) := by
  simp [weightedTests,List.getD_eq_getElem?_getD,hi,Nat.lt_succ_of_le hj]

variable {n a : ℕ} (m : ℕ) (b : Table.Sides n) (R : Record b.2 a)
    (f : ℕ → ℕ → List ℕ) (g : Cycles (Table.rep b.1) → ℕ → Scalar m)
    (ok : ∀ (i : Fin n) (d : ℕ), f i.val d = baseCodec.encode m (g (classOf (Table.rep b.1) i) d))

include ok

theorem weightedStrip_eq (B : Block b.2 a) :
    weightedStrip m n (header b) (matrixOf R) f (rowBlock B) =
      baseCodec.encode m (rowTable (Fintype.card (Stars R.1 B)) a (rowWeight R.1 g B)
        (Fin.last (Fintype.card (Stars R.1 B)))) := by
  let s := stripInput n (header b) (matrixOf R) (rowBlock B)
  have height : s.2.length = a := by simp [s,stripInput,stripRows,rowBlock]
  have width : s.1.length = Fintype.card (Stars R.1 B) := starColumns_length b R B
  change WeightedRows.count m s.1.length (weightedTests n (rowBlock B).2 s f) = _
  rw [width]
  apply WeightedRows.count_eq
  · simp only [weightedTests,List.length_map,List.length_range,height]
  · intro i j hj
    rw [weightedTests_get _ _ _ _ (height.symm ▸ i.isLt) (hj.trans_eq width.symm),
      rowLabel,ok]
    unfold s
    rw [stripRows_get b R B]
    simp only [rowWeight,degreeAt,(on_side B i).2]
    rfl

theorem weightedValue_eq :
    weightedValue m n a (header b) (matrixOf R) f = baseCodec.encode m (evaluate R.1 g) := by
  let blocks := (univ : Finset (Block b.2 a)).toList
  have perm : Relation.Comp (fun u v => u = v.map rowBlock) List.Perm
      (rowBlocks n a (header b)) blocks := by
    rw [List.eq_map_comp_perm]
    exact rowBlocks_perm b a
  obtain ⟨ordered,eq,reorder⟩ := perm
  rw [weightedValue,evaluate]
  dsimp only
  rw [weightedFixed_eq m b R f g ok,eq,List.map_map]
  let entry := fun B : Block b.2 a => rowTable (Fintype.card (Stars R.1 B)) a (rowWeight R.1 g B)
    (Fin.last (Fintype.card (Stars R.1 B)))
  have each : weightedStrip m n (header b) (matrixOf R) f ∘ rowBlock =
      baseCodec.encode m ∘ entry := funext (weightedStrip_eq m b R f g ok)
  rw [each,← List.map_map,baseCodec.prod_eq,baseCodec.mul_eq,(reorder.map _).prod_eq]
  unfold blocks
  rw [← List.prod_toFinset _ (nodup_toList _),toList_toFinset]

end Correctness

section Time

variable {X : Type} {src : X ↪ List Bool} {m n a : X → ℕ}
    {h : X → Header} {G : X → Board} {f : X → ℕ → ℕ → List ℕ}

theorem weightedTests_time {labels : X → List ℕ} {s : X → StripData}
    (hn : ComputableInPolyTime n src encUnary)
    (hlabels : ComputableInPolyTime labels src (encList encUnary))
    (hs : ComputableInPolyTime s src encStrip)
    (hf : ComputableInPolyTime (fun p : X × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encProd src (encProd encUnary encUnary)) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedTests (n x) (labels x) (s x) (f x))
      src (encList (encList (encList encNat))) := by
  apply mapWithInput (range.comp hs.snd'.length_list')
  have x := fst src encUnary
  have i := snd src encUnary
  have label := listGetDWithInput (hlabels.comp x) i 0
  have row := listGetDWithInput (hs.snd'.comp x) i (false,0)
  apply mapWithInput (range.comp (unary_add' (hs.fst'.length_list'.comp x) (const 1)))
  have p := fst (encProd src encUnary) encUnary
  have marks := unary_add' (row.snd'.comp p) (snd _ encUnary)
  have last := unary_sub' (hn.comp p.fst') (const 1)
  have d := (row.fst'.comp p).ite (unary_sub' last marks) marks
  exact hf.comp (p.fst'.prod ((label.comp p).prod d))

theorem weightedStrip_time {B : X → RowBlock}
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hB : ComputableInPolyTime B src encRowBlock)
    (hf : ComputableInPolyTime (fun p : X × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encProd src (encProd encUnary encUnary)) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedStrip (m x) (n x) (h x) (G x) (f x) (B x))
      src (encList encNat) := by
  have data := stripInput_time hn hh hG hB
  exact WeightedRows.count_time hm data.fst'.length_list'
    (weightedTests_time hn hB.snd' data hf)

theorem weightedValue_time
    (hm : ComputableInPolyTime m src encUnary) (hn : ComputableInPolyTime n src encUnary)
    (ha : ComputableInPolyTime a src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hG : ComputableInPolyTime G src encBoard)
    (hf : ComputableInPolyTime (fun p : X × ℕ × ℕ => f p.1 p.2.1 p.2.2)
      (encProd src (encProd encUnary encUnary)) (encList encNat)) :
    ComputableInPolyTime (fun x => weightedValue (m x) (n x) (a x) (h x) (G x) (f x))
      src (encList encNat) := by
  have blocks := rowBlocks_time hn ha hh
  refine baseCodec.mul_poly hm (baseCodec.prod_poly hm ?_) (weightedFixed_time hm hn hh hG blocks hf)
  apply mapWithInput blocks
  have x := fst src encRowBlock
  have p := fst (encProd src encRowBlock) (encProd encUnary encUnary)
  exact weightedStrip_time (hm.comp x) (hn.comp x) (hh.comp x) (hG.comp x) (snd src encRowBlock)
    (hf.comp (p.fst'.prod (snd _ (encProd encUnary encUnary))))

end Time

end GraphCounting.Wilf.Degrees.Reserve.Machine
