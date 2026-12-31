module

public import GraphCounting.Wilf.DegreePositionMass

/-! # Testing the graph and its cost in a position code

A valid matrix is unchanged by taking its loopless symmetric part and
by applying the header permutation to both coordinates. Summing marks
over the rows then tests the cutoff (11.1) before any degree tests.
-/

@[expose] public section

namespace GraphCounting.Wilf.Degrees.Reserve.Machine

open Insertion Insertion.Strip Reflection.Machine

def simplePart (n : ℕ) (B : Board) : Board :=
  make n fun i j => decide (i ≠ j) && read B i j && read B j i

def permuted (n : ℕ) (h : Header) (B : Board) : Board :=
  make n fun i j => read B (h.1.getD i 0) (h.1.getD j 0)

def graphCost (n : ℕ) (h : Header) (B : Board) : ℕ :=
  ((List.range n).map fun i => Cost.charge n (h.2.getD i false) (degree n B i)).sum

def graphOK (n k : ℕ) (h : Header) (B : Board) : Bool :=
  decide (simplePart n B = B) && decide (permuted n h B = B) &&
    decide (graphCost n h B ≤ n*k)

section Correctness

open scoped Classical
variable {n : ℕ}

theorem simplePart_iff (B : Board) :
    simplePart n B = B ↔ ∃ G : SimpleGraph (Fin n), board G = B := by
  constructor
  · intro eq
    let G : SimpleGraph (Fin n) := {
      Adj i j := i ≠ j ∧ read B i.val j.val ∧ read B j.val i.val
      symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
      loopless := ⟨fun _ e => e.1 rfl⟩ }
    refine ⟨G,Eq.trans ?_ eq⟩
    symm
    apply make_eq
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [G, Bool.and_eq_true, decide_eq_true_eq, Ne, Fin.val_inj, and_assoc]
  · rintro ⟨G,rfl⟩
    apply make_eq
    intro i j
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,read_board,Ne,Fin.val_inj]
    exact ⟨fun e => e.1.2,fun e => ⟨⟨e.ne,e⟩,e.symm⟩⟩

theorem permuted_iff (b : Table.Sides n) (G : SimpleGraph (Fin n)) :
    permuted n (header b) (board G) = board G ↔ Fixes (Table.rep b.1) G := by
  have image (i : Fin n) : (header b).1.getD i.val 0 = (Table.rep b.1 i).val := by
    rw [header,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getElem_ofFn]
  have reindex : permuted n (header b) (board G) = board (G.comap (Table.rep b.1)) := by
    apply make_eq
    intro i j
    rw [image,image,read_board]
    exact decide_eq_decide.mpr Iff.rfl
  rw [reindex,board_injective.eq_iff]
  exact ⟨fun e i j => Iff.of_eq (congrArg (fun H => H.Adj i j) e),
    fun h => SimpleGraph.ext (funext fun i => funext fun j => propext (h i j))⟩

theorem graphCost_eq (b : Table.Sides n) (G : SimpleGraph (Fin n)) :
    graphCost n (header b) (board G) = Cost.total G (b.2 ∘ classOf _) := by
  rw [graphCost,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range,Cost.total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cost.at_vertex,degree_eq,header,Table.cycleWord,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

theorem graphOK_iff (k : ℕ) (b : Table.Sides n) (B : Board) :
    graphOK n k (header b) B = true ↔ ∃ F : Fixed (Table.rep b.1),
      board F.val = B ∧ Cost.total F.val (b.2 ∘ classOf _) ≤ n*k := by
  simp only [graphOK,Bool.and_eq_true,decide_eq_true_eq,simplePart_iff]
  constructor
  · rintro ⟨⟨⟨G,rfl⟩,perm⟩,cost⟩
    rw [graphCost_eq] at cost
    exact ⟨⟨G,(permuted_iff b G).mp perm⟩,rfl,cost⟩
  · rintro ⟨F,rfl,cost⟩
    rw [graphCost_eq]
    exact ⟨⟨⟨F.val,rfl⟩,(permuted_iff b F.val).mpr F.property⟩,cost⟩

end Correctness

open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {src : X ↪ List Bool} {n k : X → ℕ} {h : X → Header} {B : X → Board}

theorem simplePart_time (hn : ComputableInPolyTime n src encUnary)
    (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => simplePart (n x) (B x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have i := p.snd'
  have j := snd (encProd src encUnary) encUnary
  have M := hB.comp p.fst'
  exact bool_and' (bool_and' (bool_not.comp (unary_beq i j)) (read_time M i j))
    (read_time M j i)

theorem permuted_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => permuted (n x) (h x) (B x)) src encBoard := by
  apply make_time hn
  have p := fst (encProd src encUnary) encUnary
  have images := hh.fst'.comp p.fst'
  exact read_time (hB.comp p.fst') (listGetDWithInput images p.snd' 0)
    (listGetDWithInput images (snd _ encUnary) 0)

theorem graphCost_time (hn : ComputableInPolyTime n src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => graphCost (n x) (h x) (B x)) src encUnary := by
  apply unary_sum.comp
  apply mapWithInput (range.comp hn)
  have p := fst src encUnary
  have i := snd src encUnary
  have side := listGetDWithInput ((bitsToList.comp hh.snd').comp p) i false
  have d := degree_time (hn.comp p) (hB.comp p) i
  exact side.ite (unary_sub' (unary_sub' (hn.comp p) (const 1)) d) d

theorem graphOK_time (hn : ComputableInPolyTime n src encUnary)
    (hk : ComputableInPolyTime k src encUnary)
    (hh : ComputableInPolyTime h src encHeader) (hB : ComputableInPolyTime B src encBoard) :
    ComputableInPolyTime (fun x => graphOK (n x) (k x) (h x) (B x)) src encBool :=
  bool_and' (bool_and' (decide_eq' (simplePart_time hn hB) hB)
    (decide_eq' (permuted_time hn hh hB) hB))
    (unary_le' (graphCost_time hn hh hB) (unary_mul' hn hk))

end GraphCounting.Wilf.Degrees.Reserve.Machine
