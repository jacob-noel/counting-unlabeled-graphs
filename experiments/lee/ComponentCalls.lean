import LayerIO
import GraphForm
import GraphIso.Valence.CompProg
import GraphIso.Graph.All

/-! # Canonizing the components of an arbitrary graph

The program extracts each component in local coordinates before
calling the connected algorithm. Its output retains the multiplicity
and the enumeration order of the components, ready for sorting.
-/

namespace Placement.Components

open GraphIso GraphIso.Graph Cost Programs Cslib

abbrev ConnectedProgram :=
  (v : Ty → Type) → v .nat → v Ty.graph → Rooted.Code v Ty.graph

def ConnectedWf (p : ConnectedProgram) : Prop :=
  ∀ {U V : Ty → Type} {Γ : WfCtx U V} {n : U .nat} {m : V .nat} {G : U Ty.graph} {H : V Ty.graph},
    ⟨.nat,n,m⟩ ∈ Γ → ⟨Ty.graph,G,H⟩ ∈ Γ → Prog.Wf true Γ (p U n G) (p V m H)

def ConnectedRuns (Δ : ℕ) (p : ConnectedProgram) (cost : ℕ → ℕ) : Prop :=
  ∀ {N : ℕ} {G : GraphData}, G.ValidD Δ N → Conn N G →
    Rooted.Executes (p Ty.denote N G) (connectedForm Δ N G) (cost N)

def formsProg (p : ConnectedProgram) {v : Ty → Type} (n : v .nat) (G : v Ty.graph) :
    Rooted.Code v (.list Ty.graph) :=
  .bind (compsProg n G) fun components =>
  mapList components fun cs =>
    .bind (.op1 .length cs) fun k =>
    .bind (subGProg G cs) fun H =>
    p v k H

variable {p : ConnectedProgram} {Δ N c d : ℕ} {cost : ℕ → ℕ} {G : GraphData}

theorem wf_formsProg (wf : ConnectedWf p) {U V : Ty → Type} {Γ : WfCtx U V}
    {n : U .nat} {m : V .nat} {g : U Ty.graph} {h : V Ty.graph}
    (hn : ⟨.nat,n,m⟩ ∈ Γ) (hg : ⟨Ty.graph,g,h⟩ ∈ Γ) :
    Prog.Wf true Γ (formsProg p n g) (formsProg p m h) := by
  unfold formsProg
  refine .bind (wf_compsProg hn hg) fun _ _ =>
    wf_mapList (List.Mem.head _) fun _ inc _ _ hcs =>
      .bind (.prim _ (.cons hcs .nil)) fun _ _ =>
      .bind (wf_subGProg (List.mem_cons_of_mem _ (inc (by simp [hg])))
        (List.mem_cons_of_mem _ hcs)) fun _ _ =>
      wf (by simp) (List.Mem.head _)

/-- Use a polynomial majorant for the connected cost so that it
can be charged at the full graph order for every component. -/
def formsCost (Δ c d N : ℕ) :=
  Valence.compsCost Δ N +
    (N * (N+1 + Valence.subGCost Δ N + c*(N+1)^d + 3) + 2)

theorem formsCost_poly (Δ c d : ℕ) : PolynomiallyBounded (formsCost Δ c d) := by
  unfold formsCost Valence.compsCost Valence.compStepCost Valence.levelsCost Valence.subGCost
  fun_prop

theorem run_formsProg (run : ConnectedRuns Δ p cost) (bound : ∀ n, cost n ≤ c*(n+1)^d)
    (hg : G.ValidD Δ N) :
    Rooted.Executes (formsProg p N G) ((comps N G).map (form (connectedForm Δ) G))
      (formsCost Δ c d N) := by
  unfold formsProg formsCost
  refine RunsWithin.bind (Valence.RunsWithin.compsProg hg) ?_
  refine (RunsWithin.mapList_le (a' := .list .nat) (b' := Ty.graph)
    (c := N+1 + Valence.subGCost Δ N + c*(N+1)^d) ?_).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ length_comps_le) 2)
  intro cs mem
  have small := length_le_of_mem_comps mem
  have valid := valid_subG (closed_of_mem_comps hg mem) (nodup_of_mem_comps mem) hg
  have call := run valid (conn_subG hg mem)
  have sub := Valence.subGCost_mono (Δ := Δ) small
  have time : cost cs.length ≤ c*(N+1)^d := (bound _).trans (by gcongr)
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (Valence.RunsWithin.subGProg hg.deg cs)
    exact call
  case hc =>
    simp only [Prim.cost,Args.head_cons]
    omega

theorem forms_poly (run : ConnectedRuns Δ p cost) (poly : PolynomiallyBounded cost) :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ {N : ℕ} {G : GraphData}, G.ValidD Δ N →
      Rooted.Executes (formsProg p N G) ((comps N G).map (form (connectedForm Δ) G)) (f N) := by
  obtain ⟨c,d,bound⟩ := polynomiallyBounded_iff_le.mp poly
  exact ⟨_,formsCost_poly Δ c d,fun h => run_formsProg run bound h⟩

end Placement.Components

#print axioms Placement.Components.wf_formsProg
#print axioms Placement.Components.run_formsProg
#print axioms Placement.Components.forms_poly
