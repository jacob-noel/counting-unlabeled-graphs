import RelabelGraph
import GraphIso.Graph.StepProg

/-! # Cost of moving a graph to new vertex labels

For each new position, read the corresponding old row and translate
its entries by the inverse permutation.
-/

namespace Placement

open GraphIso Cost Programs GraphIso.Graph

def relabelProg {S : Signature} {rec : Ty × Ty} {v : Ty → Type}
    (G : v Ty.graph) (p : v Ty.perm) : Prog S rec v Ty.graph :=
  .bind (.op1 .fst p) fun f =>
  .bind (.op1 .snd p) fun g =>
  mapArray f fun u =>
    .bind (.op2 .arrayGet G u) fun row =>
    mapList row fun v => .op2 .arrayGet g v

theorem wf_relabelProg {S : Signature} {rec : Ty × Ty} {r : Bool}
    {U V : Ty → Type} {Γ : WfCtx U V} {G : U Ty.graph} {H : V Ty.graph}
    {p : U Ty.perm} {q : V Ty.perm} (graph : ⟨Ty.graph,G,H⟩ ∈ Γ) (perm : ⟨Ty.perm,p,q⟩ ∈ Γ) :
    Prog.Wf (S := S) (rec := rec) r Γ (relabelProg G p) (relabelProg H q) := by
  unfold relabelProg mapArray mapList
  prog_wf

theorem run_relabelProg {S : Signature} {a b : Ty} {X : Ctx S}
    {body : a.denote → Prog S (a,b) Ty.denote b} {N Δ : ℕ} {G : GraphData} {p : PermData}
    (hg : G.ValidD Δ N) (hp : p.Valid N) :
    RunsWithin X body (relabelProg G p) (relabel G p) (N*(4*Δ+8)+6) := by
  have row (u : ℕ) : RunsWithin X body
      (.bind (.op2 (.arrayGet (a := .list .nat)) G u) fun ns =>
        Programs.mapList (a' := .nat) (b' := .nat) ns fun v => .op2 (.arrayGet (a := .nat)) p.2 v)
      ((nbrs G u).map (get p.2)) (4*Δ+3) := by
    refine RunsWithin.bind_le (RunsWithin.prim _ _)
      (RunsWithin.mapList_le (a' := .nat) (b' := .nat) (F := get p.2) (xs := nbrs G u) (c := 1) fun _ _ =>
        RunsWithin.prim_le rfl le_rfl) ?_
    have := hg.deg u
    simp only [Prim.cost]
    omega
  unfold relabelProg relabel
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.mapArray (a' := .nat) (b' := .list .nat) (arr := p.1)
      (F := fun u => (nbrs G u).map (get p.2)) (c := 4*Δ+3) fun u _ => row u
  case hc =>
    simp only [Prim.cost,hp.size_fwd,add_assoc,show 3+5=8 by rfl]
    omega

end Placement

#print axioms Placement.run_relabelProg
