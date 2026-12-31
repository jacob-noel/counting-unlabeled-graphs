import LayerCosts
import RootedForm
import GraphIso.Coherent.ListProg
import GraphIso.Valence.LevelsProg

/-! # Costed preprocessing for a root edge

Compute distances from the two roots. To realize the stable sort of
the vertices by level, sort the pairs [level, original position].
The same sorted list gives the level array, the forward permutation
and, by looking up positions, its inverse.
-/

namespace Placement.Rooted

open GraphIso GraphIso.Graph Cost Machine Programs Cslib
open GraphIso.Coherent (sortProg cmpNProg ord3)

variable {v U V : Ty → Type} {Γ : WfCtx U V} {r : Bool}

/-! ## Stable sorting by level -/

private def key (lev : Array ℕ) (i : ℕ) : List ℕ := [get lev i,i]

private def vertex (l : List ℕ) : ℕ := l.getD 1 0

/-- In an insertion into the sorted tail, the inserted vertex originally
preceded every vertex now in the tail. The second key breaks ties exactly
as a stable insertion by level would. -/
private theorem sort_keys (lev : Array ℕ) {xs : List ℕ} (inc : xs.Pairwise (· < ·)) :
    ((xs.map (key lev)).insertionSort (· ≤ ·)) =
      (xs.insertionSort (fun i j => get lev i ≤ get lev j)).map (key lev) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp inc
    rw [List.map_cons,List.insertionSort_cons,List.insertionSort_cons,ih tail]
    symm
    apply List.map_orderedInsert
    intro j hj
    have lt := first j ((List.mem_insertionSort _).mp hj)
    unfold key
    constructor
    · intro le
      rcases le.eq_or_lt with e|less
      · rw [e]
        exact le_of_lt (List.Lex.cons (List.Lex.rel lt))
      · exact le_of_lt (List.Lex.rel less)
    · intro le
      exact not_lt.mp fun h => not_lt.mpr le (List.Lex.rel h)

private theorem sorted_keys (N : ℕ) (lev : Array ℕ) :
    (((List.range N).map (key lev)).insertionSort (· ≤ ·)).map vertex = levelOrder N lev := by
  rw [sort_keys lev List.pairwise_lt_range,List.map_map]
  exact List.map_id _

private def keyProg (lev : v (.array .nat)) (i : v .nat) :
    Prog Signature.empty (A,B) v (.list .nat) :=
  .bind (.op2 .arrayGet lev i) fun level =>
  .bind (.op0 .nil) fun empty =>
  .bind (.op2 .cons i empty) fun tail =>
  .op2 .cons level tail

private def vertexProg (l : v (.list .nat)) : Prog Signature.empty (A,B) v .nat :=
  .caseList l (.op0 (.natLit 0)) fun _ tail =>
    .caseList tail (.op0 (.natLit 0)) fun i _ => .ret i

def levelOrderProg (vs : v (.list .nat)) (lev : v (.array .nat)) :
    Prog Signature.empty (A,B) v (.list .nat) :=
  .bind (mapList vs (keyProg lev)) fun keys =>
  .bind (sortProg cmpNProg keys) fun sorted =>
  mapList sorted vertexProg

theorem wf_levelOrderProg {xs : U (.list .nat)} {ys : V (.list .nat)}
    {l : U (.array .nat)} {m : V (.array .nat)}
    (hv : ⟨.list .nat,xs,ys⟩ ∈ Γ) (hl : ⟨.array .nat,l,m⟩ ∈ Γ) :
    Prog.Wf r Γ (levelOrderProg xs l) (levelOrderProg ys m) := by
  refine .bind (wf_mapList hv ?_) fun _ _ =>
    .bind (Coherent.wf_sortProg Coherent.wfCmp_cmpN (by simp)) fun _ _ =>
      wf_mapList (by simp) ?_
  · intro _ sub _ _ hx
    have := sub hl
    unfold keyProg
    prog_wf
  · intro _ _ _ _ hx
    unfold vertexProg
    prog_wf

def levelOrderCost (N : ℕ) := N*7+2 + (N*(N*(36+12)+10)+N+2) + (N*5+2)

private theorem read_keys (lev : Array ℕ) (i : ℕ) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (keyProg lev i) (key lev i) 4 := by
  unfold keyProg key
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => exact le_rfl

private theorem read_vertex (i j : ℕ) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (vertexProg [i,j]) (vertex [i,j]) 2 := by
  unfold vertexProg
  apply RunsWithin.mono
  case h =>
    run_with RunsWithin.caseList_cons _
    run_with RunsWithin.caseList_cons _
    exact RunsWithin.ret _
  case hc => exact le_rfl

theorem run_levelOrderProg (N : ℕ) (lev : Array ℕ) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (levelOrderProg (List.range N) lev) (levelOrder N lev) (levelOrderCost N) := by
  let keys := (List.range N).map (key lev)
  have sort : RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (sortProg cmpNProg keys) (keys.insertionSort (· ≤ ·))
      (keys.length * (keys.length * (36 + 12) + 10) + keys.length + 2) := by
    apply Coherent.RunsWithin.sortProg (e := ord3) (fun _ _ => rfl)
    intro x hx y
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Coherent.RunsWithin.cmpNProg (key lev i) y
  rw [← sorted_keys N lev]
  unfold levelOrderProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.mapList_le (F := key lev) fun i _ => read_keys lev i)
    run_step sort
    refine RunsWithin.mapList_le (a' := .list .nat) (b' := .nat) (F := vertex) (c := 2) ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((List.mem_insertionSort _).mp hx)
    exact read_vertex _ _
  case hc =>
    simp only [levelOrderCost,keys,List.length_insertionSort,List.length_map,List.length_range]
    omega

/-! ## Reading the permutation in both directions -/

def levelPermProg (vs order : v (.list .nat)) : Prog Signature.empty (A,B) v Ty.perm :=
  .bind (.op1 .arrayOfList order) fun fwd =>
  .bind (mapList vs (Graph.idxOfProg order)) fun positions =>
  .bind (.op1 .arrayOfList positions) fun bwd =>
  .op2 .pair fwd bwd

theorem wf_levelPermProg {xs x : U (.list .nat)} {ys y : V (.list .nat)}
    (hv : ⟨.list .nat,xs,ys⟩ ∈ Γ) (ho : ⟨.list .nat,x,y⟩ ∈ Γ) :
    Prog.Wf r Γ (levelPermProg xs x) (levelPermProg ys y) := by
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_mapList (by simp [hv]) ?_) fun _ _ => ?_
  · intro _ sub _ _ h
    exact Graph.wf_idxOfProg (sub (by simp [ho])) h
  · prog_wf

def levelPermCost (N : ℕ) := N * (9*N+7) + 2*N + 5

private theorem levelSort_eq (N : ℕ) (lev : Array ℕ) :
    levelSort N lev = ((levelOrder N lev).toArray,
      ((List.range N).map (levelOrder N lev).idxOf).toArray) := by
  have eq := map_getD_range (levelOrder N lev)
  rw [levelOrder_length] at eq
  rw [levelSort,Graph.PermData.ofFun,eq]

theorem run_levelPermProg (N : ℕ) (lev : Array ℕ) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (levelPermProg (List.range N) (levelOrder N lev)) (levelSort N lev) (levelPermCost N) := by
  rw [levelSort_eq]
  unfold levelPermProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mapList_le (F := (levelOrder N lev).idxOf)
      fun i _ => Graph.RunsWithin.idxOfProg (levelOrder N lev) i)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc =>
    simp only [levelPermCost,Prim.cost,Args.head_cons,List.length_range,List.length_map,
      levelOrder_length,show 9*N+4+3 = 9*N+7 by omega]
    omega

/-! ## The complete preprocessing program -/

def arrangeProg (N : v .nat) (G : v Ty.graph) (a b : v .nat) :
    Prog Signature.empty (A,B) v (.prod (.array .nat) Ty.graph) :=
  .bind (.op0 .nil) fun empty =>
  .bind (.op2 .cons b empty) fun tail =>
  .bind (.op2 .cons a tail) fun roots =>
  .bind (Graph.levelsProg N G roots) fun lev =>
  .bind (.op1 .range N) fun vs =>
  .bind (levelOrderProg vs lev) fun order =>
  .bind (levelPermProg vs order) fun perm =>
  .bind (relabelProg G perm) fun graph =>
  .bind (Graph.mapGetProg lev order) fun sorted =>
  .bind (.op1 .arrayOfList sorted) fun out =>
  .op2 .pair out graph

theorem wf_arrangeProg {N a b : U .nat} {M c d : V .nat} {G : U Ty.graph} {H : V Ty.graph}
    (hn : ⟨.nat,N,M⟩ ∈ Γ) (hg : ⟨Ty.graph,G,H⟩ ∈ Γ)
    (ha : ⟨.nat,a,c⟩ ∈ Γ) (hb : ⟨.nat,b,d⟩ ∈ Γ) :
    Prog.Wf r Γ (arrangeProg N G a b) (arrangeProg M H c d) := by
  refine .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (Graph.wf_levelsProg (by simp [hn]) (by simp [hg]) (by simp)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_levelOrderProg (by simp) (by simp)) fun _ _ =>
    .bind (wf_levelPermProg (by simp) (by simp)) fun _ _ =>
    .bind (wf_relabelProg (by simp [hg]) (by simp)) fun _ _ => ?_
  unfold Graph.mapGetProg mapList
  prog_wf

def arrangeCost (Δ N : ℕ) :=
  3 + Valence.levelsCost Δ N 2 + (N+1) + levelOrderCost N + levelPermCost N +
    (N*(4*Δ+8)+6) + (4*N+2) + (N+1) + 1

theorem arrangeCost_poly (Δ : ℕ) : PolynomiallyBounded (arrangeCost Δ) := by
  unfold arrangeCost Valence.levelsCost levelOrderCost levelPermCost
  fun_prop

variable {N Δ a b : ℕ} {G : GraphData}

theorem run_arrange_valid (hg : G.ValidD Δ N) (a b : ℕ) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (arrangeProg N G a b)
      (sortedLevels N (levels N G [a,b]),arrange N (levels N G [a,b]) G)
      (arrangeCost Δ N) := by
  unfold arrangeProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Valence.RunsWithin.levelsProg hg [a,b])
    run_step (RunsWithin.prim _ _)
    run_step (run_levelOrderProg N _)
    run_step (run_levelPermProg N _)
    run_step (run_relabelProg hg (levelSort_valid N _))
    run_step (Graph.RunsWithin.mapGetProg _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc =>
    simp only [Prim.cost,Args.head_cons,Graph.mapGet,List.length_map,levelOrder_length,
      show [a,b].length = 2 by rfl,arrangeCost]
    omega

theorem run_arrangeProg (hg : G.ValidD Δ N) (hc : Conn N G) (hd : 2 ≤ Δ) (e : Adj G a b) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (arrangeProg N G a b)
      (sortedLevels N (levels N G [a,b]),arrange N (levels N G [a,b]) G)
      (arrangeCost Δ N) :=
  run_arrange_valid (edge_layered hg hc hd e).valid a b

end Placement.Rooted

#print axioms Placement.Rooted.wf_arrangeProg
#print axioms Placement.Rooted.run_arrangeProg
#print axioms Placement.Rooted.arrangeCost_poly
