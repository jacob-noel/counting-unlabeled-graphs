import LayerIO
import GraphForm
import GraphCounting.Wilf.DegreeReflectionMachine

/-! # Reading a Boolean adjacency matrix

The board already fixes vertex order. In each row retain the column
indices carrying a true bit. Their increasing order agrees with Lee's
adjacency list for the corresponding simple graph.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost Programs Rooted Cslib
open GraphCounting.Wilf.Degrees.Reflection.Machine (board)

variable {n : ℕ} {v : Ty → Type}

private def boardRow (n : ℕ) (bits : List Bool) : List ℕ :=
  (List.range n).filter fun j => bits.toArray.getD j false

private theorem board_data (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((board G).map (boardRow n)).toArray = GraphData.ofSimpleGraph G := by
  apply Array.toList_inj.mp
  rw [List.toList_toArray,GraphData.ofSimpleGraph,Array.toList_ofFn,board,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,boardRow,← List.map_coe_finRange_eq_range,List.filter_map]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro j _
  simp [Array.getD_eq_getD_getElem?]

private def boardRowProg (indices : v (.list .nat)) (bits : v (.list .bool)) :
    Code v (.list .nat) :=
  .bind (.op1 .arrayOfList bits) fun row =>
  Luks.filterList indices fun j => .op2 .arrayGet row j

def boardInput (B : v (.list (.list .bool))) : Code v Ty.graph :=
  .bind (.op1 .length B) fun n =>
  .bind (.op1 .range n) fun indices =>
  .bind (mapList B (boardRowProg indices)) fun rows =>
  .op1 .arrayOfList rows

theorem wf_boardInput {U V : Ty → Type} {Γ : WfCtx U V}
    {B : U (.list (.list .bool))} {B' : V (.list (.list .bool))}
    (hb : ⟨.list (.list .bool),B,B'⟩ ∈ Γ) :
    Prog.Wf true Γ (boardInput B) (boardInput B') := by
  unfold boardInput
  refine .bind (.prim _ (.cons hb .nil)) fun _ _ =>
    .bind (.prim _ (.cons List.mem_cons_self .nil)) fun _ _ =>
    .bind (wf_mapList (by simp [hb]) fun _ hΓ _ _ hr => ?_) fun _ _ =>
    .prim _ (.cons List.mem_cons_self .nil)
  unfold boardRowProg
  refine .bind (.prim _ (.cons hr .nil)) fun _ _ =>
    wf_filterList (List.mem_cons_of_mem _ (hΓ List.mem_cons_self)) fun _ h _ _ hj =>
    .prim _ (.cons (h List.mem_cons_self) (.cons hj .nil))

def boardInputCost (n : ℕ) := n * (6*n+6) + 3*n + 5

theorem boardInputCost_poly : PolynomiallyBounded boardInputCost := by
  unfold boardInputCost
  fun_prop

private theorem run_boardRow {bits : List Bool} (len : bits.length = n) :
    Executes (boardRowProg (List.range n) bits) (boardRow n bits) (6*n+3) := by
  unfold boardRowProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    refine Luks.RunsWithin.filterList (a' := .nat) (c := 1) (P := fun j => bits.toArray.getD j false)
      (fun _ _ => ?_)
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,List.length_range,len]
    omega

theorem run_boardInput (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Executes (boardInput (board G)) (GraphData.ofSimpleGraph G) (boardInputCost n) := by
  have size : (board G).length = n := List.length_ofFn
  have len (bits : List Bool) (hb : bits ∈ board G) : bits.length = n := by
    unfold board at hb
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hb
    rw [List.getElem_ofFn,List.length_ofFn]
  rw [← board_data G]
  unfold boardInput
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim_le size le_rfl)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mapList_le (F := boardRow n) fun bits hb => run_boardRow (len bits hb))
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [Prim.cost,Args.head_cons,List.length_map,size,boardInputCost,
      show 6*n + 3 + 3 = 6*n + 6 by omega]
    omega

end Placement
