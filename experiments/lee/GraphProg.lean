import ConnectedProg
import AssembleProg
import GraphBitTime

/-! # Canonization of bounded-degree graphs in polynomial bit time

The sole input is the adjacency table. The machine reads its order,
canonizes each component, and sorts and joins the resulting tables.
The order bound on the join follows from the partition of the vertices.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost TM Rooted Components Cslib Turing.MultiTapeTM

def graphProg (Δ : ℕ) (v : Ty → Type) (G : v Ty.graph) : Code v Ty.graph :=
  .bind (.op1 .arraySize G) fun n =>
  .bind (formsProg (connectedProg Δ) n G) assembleProg

theorem wf_graphProg (Δ : ℕ) {U V : Ty → Type} {Γ : WfCtx U V}
    {G : U Ty.graph} {H : V Ty.graph} (hg : ⟨Ty.graph,G,H⟩ ∈ Γ) :
    Prog.Wf true Γ (graphProg Δ U G) (graphProg Δ V H) :=
  .bind (.prim _ (.cons hg .nil)) fun _ _ =>
    .bind (wf_formsProg (wf_connectedProg Δ) List.mem_cons_self (by simp [hg]))
      fun _ _ => wf_assembleProg List.mem_cons_self

variable {Δ N : ℕ} {G : GraphData}

private theorem joinRuns (hd : 2 ≤ Δ) (hg : G.ValidD Δ N) :
    Executes (assembleProg ((comps N G).map (Components.form (connectedForm Δ) G)))
      (graphForm Δ N G) (assembleCost Δ N) := by
  have good (cs) (mem : cs ∈ comps N G) :
      (Components.form (connectedForm Δ) G cs).ValidD Δ cs.length :=
    (connected_sound hd (sub_valid hg mem) (conn_subG hg mem)).1
  apply run_assembleProg
  · intro X mem
    obtain ⟨cs,h,rfl⟩ := List.mem_map.mp mem
    rw [(good cs h).size]
    exact good cs h
  · rw [List.length_map]
    exact length_comps_le
  · have sizes : ((comps N G).map (Components.form (connectedForm Δ) G)).map Array.size =
        (comps N G).map List.length := by
      rw [List.map_map]
      exact List.map_congr_left fun cs h => (good cs h).size
    rw [sizes,← List.length_flatten,(covers hg).length_eq,List.length_range]

theorem graphRuns (hd : 2 ≤ Δ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
    ∀ {N : ℕ} {G : GraphData}, G.ValidD Δ N →
      Executes (graphProg Δ Ty.denote G) (graphForm Δ N G) (cost N) := by
  obtain ⟨_,poly,run⟩ := connectedRuns hd
  obtain ⟨budget,poly',calls⟩ := forms_poly run poly
  refine ⟨fun n => 1 + (budget n + assembleCost Δ n),?_,?_⟩
  · have := assembleCost_poly Δ
    fun_prop
  intro N G hg
  obtain rfl := hg.size
  unfold graphProg
  run_step (RunsWithin.prim _ _)
  run_step (calls hg)
  exact joinRuns hd hg

theorem graph_poly (hd : 2 ≤ Δ) :
    ∃ f : List Sym → List Sym, ComputableInPolyTime f
      (encList (encFinite Sym)) (encList (encFinite Sym)) ∧
      ∀ {n : ℕ} {g : GraphData}, g.ValidD Δ n →
        f (ser Ty.graph g) = ser Ty.graph (graphForm Δ n g) := by
  obtain ⟨_,poly,run⟩ := graphRuns hd
  exact graph_poly_of_program hd (graphProg Δ)
    (fun _ _ => wf_graphProg Δ List.mem_cons_self) poly run

end Placement

#print axioms Placement.graph_poly
