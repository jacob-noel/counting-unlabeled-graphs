import LayerIO
import ConnectedForm

/-! # Sorting the rows of a bounded-degree adjacency table

The comparison sort works on one input row at a time. Its cost is
bounded in terms of the degree, uniformly over vertex labels.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost Programs Coherent Rooted Cslib

def standardProg {v : Ty → Type} (N : v .nat) (G : v Ty.graph) : Code v Ty.graph :=
  .bind (.op1 .range N) fun vertices =>
  .bind (mapList vertices fun u =>
    .bind (.op2 .arrayGet G u) fun row => sortProg cmpNatProg row) fun rows =>
  .op1 .arrayOfList rows

theorem wf_standardProg {U V : Ty → Type} {Γ : WfCtx U V}
    {n : U .nat} {m : V .nat} {G : U Ty.graph} {H : V Ty.graph}
    (hn : ⟨.nat,n,m⟩ ∈ Γ) (hg : ⟨Ty.graph,G,H⟩ ∈ Γ) :
    Prog.Wf true Γ (standardProg n G) (standardProg m H) := by
  unfold standardProg
  refine .bind (.prim _ (.cons hn .nil)) fun _ _ =>
    .bind (wf_mapList List.mem_cons_self fun _ hΓ _ _ hu => ?_) fun _ _ =>
    .prim _ (.cons List.mem_cons_self .nil)
  exact .bind (.prim _ (.cons (hΓ (by simp [hg])) (.cons hu .nil))) fun _ _ =>
    wf_sortProg wfCmp_cmpNat List.mem_cons_self

def standardCost (Δ N : ℕ) := N * (Cut.sortCost Δ 5 + 4) + 2*N + 4

theorem standardCost_poly (Δ : ℕ) : PolynomiallyBounded (standardCost Δ) := by
  unfold standardCost
  fun_prop

theorem run_standardProg {Δ N : ℕ} {G : GraphData} (hg : G.ValidD Δ N) :
    Executes (standardProg N G) (standard N G) (standardCost Δ N) := by
  have row (u : ℕ) : Executes
      (.bind (.op2 (.arrayGet (a := .list .nat)) G u) fun xs => sortProg cmpNatProg xs)
      ((nbrs G u).insertionSort (· ≤ ·)) (1 + Cut.sortCost Δ 5) := by
    run_step (RunsWithin.prim _ _)
    apply RunsWithin.mono
    case h =>
      exact Coherent.RunsWithin.sortProg (ce := 5) (e := ord3) (fun _ _ => rfl)
        fun x _ y => Coherent.RunsWithin.cmpNatProg x y
    case hc =>
      unfold Cut.sortCost
      gcongr <;> exact hg.deg u
  unfold standardProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mapList_le (F := fun u => (nbrs G u).insertionSort (· ≤ ·))
      fun u _ => row u)
    exact RunsWithin.prim_le rfl le_rfl
  case hc =>
    simp only [Prim.cost,Prim.eval,Args.head_cons,List.length_map,List.length_range,
      standardCost,show 1 + Cut.sortCost Δ 5 + 3 = Cut.sortCost Δ 5 + 4 by omega]
    omega

end Placement
