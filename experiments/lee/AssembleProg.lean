import ComponentForm
import LayerIO
import GraphIso.Coherent.ListProg
import GraphIso.Graph.LevelsProg

/-! # Time for sorting and joining canonical components

The comparison reads the adjacency lists lexicographically. Joining
the tables runs from right to left, shifting the accumulated graph
by the size of the next component. At every step the number of
vertices already joined plus those still pending is at most N.
-/

namespace Placement.Components

open GraphIso GraphIso.Graph Cost Programs Cslib
open GraphIso.Coherent (cmpLProg sortProg ord3)
open Placement.Rooted (Code Executes)

variable {v U V : Ty → Type} {Γ : WfCtx U V} {r : Bool}
  {Δ N : ℕ} {xs : List GraphData}

/-! ## Comparing the adjacency tables -/

def sortedProg (xs : v (.list Ty.graph)) : Code v (.list Ty.graph) :=
  .bind (mapList xs (fun g => .op1 .arrayToList g)) fun tables =>
  .bind (sortProg cmpLProg tables) fun ordered =>
  mapList ordered (fun t => .op1 .arrayOfList t)

theorem wf_sortedProg {xs : U (.list Ty.graph)} {ys : V (.list Ty.graph)}
    (hxs : ⟨.list Ty.graph,xs,ys⟩ ∈ Γ) :
    Prog.Wf r Γ (sortedProg xs) (sortedProg ys) := by
  refine .bind (wf_mapList hxs ?_) fun _ _ =>
    .bind (Coherent.wf_sortProg Coherent.wfCmp_cmpL (by simp)) fun _ _ =>
    wf_mapList (by simp) ?_
  all_goals intro _ _ _ _ h; prog_wf

private theorem row_bound {G : GraphData} (valid : G.ValidD Δ G.size) :
    ∀ l ∈ G.toList, l.length ≤ Δ := by
  intro l hl
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hl
  rw [Array.length_toList] at hi
  simpa [nbrs,Array.getD_eq_getD_getElem?,hi] using valid.deg i

private theorem size_bound (sum : (xs.map Array.size).sum ≤ N) {G : GraphData}
    (mem : G ∈ xs) : G.size ≤ N :=
  (le_sum_of_mem_nat (List.mem_map_of_mem mem)).trans sum

def sortedCost (Δ N : ℕ) :=
  let cmp := N*(14*Δ+17)+8
  let convert := N*(N+1+3)+2
  convert + (N*(N*(cmp+12)+10)+N+2) + convert

theorem run_sortedProg (valid : ∀ G ∈ xs, G.ValidD Δ G.size)
    (len : xs.length ≤ N) (sum : (xs.map Array.size).sum ≤ N) :
    Executes (sortedProg xs) (sorted xs) (sortedCost Δ N) := by
  let tables := xs.map Array.toList
  have sort : Executes (sortProg cmpLProg tables) (tables.insertionSort (· ≤ ·))
      (tables.length * (tables.length * (N*(14*Δ+17)+8+12)+10) + tables.length + 2) := by
    apply Coherent.RunsWithin.sortProg (e := ord3) (fun _ _ => rfl)
    intro x hx y
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    apply (Coherent.RunsWithin.cmpLProg (row_bound (valid g hg)) y).mono
    rw [Array.length_toList]
    have := size_bound sum hg
    gcongr
  have read : Executes
      (mapList (a' := Ty.graph) (b' := .list (.list .nat)) xs (fun g => .op1 .arrayToList g))
      tables (xs.length*(N+1+3)+2) := by
    refine RunsWithin.mapList_le (a' := Ty.graph) (b' := .list (.list .nat))
      (F := Array.toList) (c := N+1) ?_
    exact fun _ mem => RunsWithin.prim_le rfl (Nat.add_le_add_right (size_bound sum mem) 1)
  unfold sortedProg sorted
  apply RunsWithin.mono
  case h =>
    run_step read
    run_step sort
    refine RunsWithin.mapList_le (a' := .list (.list .nat)) (b' := Ty.graph)
      (F := List.toArray) (c := N+1) ?_
    intro x hx
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp hx)
    refine RunsWithin.prim_le rfl ?_
    simp only [Prim.cost,Args.head_cons,Array.length_toList]
    exact Nat.add_le_add_right (size_bound sum hg) 1
  case hc =>
    simp only [tables,sortedCost,List.length_insertionSort,List.length_map,add_assoc]
    gcongr

/-! ## Concatenating components of arbitrary sizes -/

def prependProg (acc g : v Ty.graph) : Code v Ty.graph :=
  .bind (.op1 .arraySize g) fun n => unionProg n g acc

theorem wf_prependProg {a g : U Ty.graph} {b h : V Ty.graph}
    (ha : ⟨Ty.graph,a,b⟩ ∈ Γ) (hg : ⟨Ty.graph,g,h⟩ ∈ Γ) :
    Prog.Wf r Γ (prependProg a g) (prependProg b h) :=
  .bind (.prim _ (by prog_wf)) fun _ _ =>
    wf_unionProg (by simp) (by simp [hg]) (by simp [ha])

def prependCost (Δ N : ℕ) := N*(4*Δ+7)+7

/-- The library program shifts the second graph. Here its size may
differ from the size of the first graph. -/
theorem run_prependProg {acc g : GraphData} (valid : acc.ValidD Δ acc.size)
    (bound : g.size + acc.size ≤ N) :
    Executes (prependProg acc g) (GraphData.union g.size g acc) (prependCost Δ N) := by
  unfold prependProg unionProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mapList_le (c := 4*Δ+2) fun l hl =>
      (Graph.RunsWithin.shiftProg g.size l).mono (by have := row_bound valid l hl; omega))
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim_le (union_eq g.size g acc) le_rfl
  case hc =>
    simp only [Prim.cost,Prim.eval,Args.head_cons,List.length_append,List.length_map,
      Array.length_toList,prependCost]
    have h := Nat.mul_le_mul_right (4*Δ+7) bound
    have extra := Nat.zero_le (g.size*Δ)
    ring_nf at h ⊢
    omega

private def prepend (acc g : GraphData) := GraphData.union g.size g acc

/-- The charge for every invocation uses the same bound N. -/
private theorem run_fold {acc : GraphData} (good : acc.ValidD Δ acc.size)
    (valid : ∀ G ∈ xs, G.ValidD Δ G.size) (sum : acc.size + (xs.map Array.size).sum ≤ N) :
    Executes (.foldList (a := Ty.graph) (b := Ty.graph) xs acc prependProg)
      (xs.foldl prepend acc) (xs.length * (prependCost Δ N + 1)) := by
  induction xs generalizing acc with
  | nil => simpa using RunsWithin.foldList_nil
  | cons g xs ih =>
    rw [List.map_cons,List.sum_cons] at sum
    have valid' : (prepend acc g).ValidD Δ (prepend acc g).size := by
      unfold prepend
      rw [size_union]
      exact union_valid (valid g List.mem_cons_self) good
    have tail := ih valid' (fun G h => valid G (List.mem_cons_of_mem _ h))
      (by unfold prepend; rw [size_union]; omega)
    refine (RunsWithin.foldList_cons (run_prependProg (g := g) (N := N) good (by omega))
      tail).mono ?_
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Sorting then folding over the reversed list implements the semantic
right fold with each graph prefixed to the already assembled tail. -/
def assembleProg (xs : v (.list Ty.graph)) : Code v Ty.graph :=
  .bind (sortedProg xs) fun ordered =>
  .bind (.op1 .reverse ordered) fun reversed =>
  .bind (.op0 .nil) fun empty =>
  .bind (.op1 .arrayOfList empty) fun init =>
  .foldList reversed init prependProg

theorem wf_assembleProg {xs : U (.list Ty.graph)} {ys : V (.list Ty.graph)}
    (hxs : ⟨.list Ty.graph,xs,ys⟩ ∈ Γ) :
    Prog.Wf r Γ (assembleProg xs) (assembleProg ys) :=
  .bind (wf_sortedProg hxs) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .foldList (by simp) (by simp) fun _ _ _ _ => wf_prependProg (by simp) (by simp)

def assembleCost (Δ N : ℕ) := sortedCost Δ N + (N+1) + 2 + N*(prependCost Δ N + 1)

theorem assembleCost_poly (Δ : ℕ) : PolynomiallyBounded (assembleCost Δ) := by
  unfold assembleCost
  simp only [sortedCost,prependCost]
  fun_prop

theorem run_assembleProg (valid : ∀ G ∈ xs, G.ValidD Δ G.size)
    (len : xs.length ≤ N) (sum : (xs.map Array.size).sum ≤ N) :
    Executes (assembleProg xs) (assemble (sorted xs)) (assembleCost Δ N) := by
  have perm : (sorted xs).reverse.Perm xs :=
    (List.reverse_perm _).trans (sorted_perm xs)
  have empty : GraphData.ValidD Δ 0 #[] := by
    have none (i j : ℕ) : ¬ Adj #[] i j := by simp [Adj,nbrs,Array.getD_eq_getD_getElem?]
    exact ⟨rfl,fun i j h => (none i j h).elim,fun _ => List.nodup_nil,
      fun i j h => (none i j h).elim,fun i => none i i,fun _ => Nat.zero_le _⟩
  have fold := run_fold (acc := #[]) (N := N) empty
    (fun G h => valid G (perm.mem_iff.mp h)) (by
      rw [(perm.map Array.size).sum_eq]
      simpa using sum)
  rw [List.foldl_reverse,perm.length_eq] at fold
  unfold assembleProg
  apply RunsWithin.mono
  case h =>
    run_step (run_sortedProg valid len sum)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact fold
  case hc =>
    simp only [Prim.cost,Prim.eval,Args.head_cons,List.length_nil,(sorted_perm xs).length_eq,
      assembleCost]
    have := Nat.mul_le_mul_right (prependCost Δ N + 1) len
    omega

end Placement.Components

#print axioms Placement.Components.wf_assembleProg
#print axioms Placement.Components.run_assembleProg
#print axioms Placement.Components.assembleCost_poly
