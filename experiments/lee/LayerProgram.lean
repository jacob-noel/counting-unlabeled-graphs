import StageMachine
import SingleRoot
import GraphIso.Valence.Entry

/-! # Canonizing one layer of a graph rooted at an edge

The layer program takes the graph, levels, layer number and generators
of the current automorphism group. The construction of the subset
domain, the induced permutations and the attachment word are all
charged here.
-/

namespace Placement.Layer

open GraphIso GraphIso.Graph GraphIso.Cost GraphIso.TM Machine Cslib

abbrev Data := Ty.prod .nat (.prod Ty.graph (.prod (.array .nat) (.prod .nat Ty.gens)))

def payload (s : Stage) (G : GraphData) (gs : GensData) : Data.denote :=
  (s.N,G,s.lev,s.r,gs)

def entry (Δ : ℕ) (v : Ty → Type) (a : v Data) :
    Prog Signature.empty (A,B) v Machine.Output :=
  .bind (.op1 .fst a) fun n =>
  .bind (.op1 .snd a) fun rest =>
  .bind (.op1 .fst rest) fun G =>
  .bind (.op1 .snd rest) fun tail =>
  .bind (.op1 .fst tail) fun lev =>
  .bind (.op1 .snd tail) fun rg =>
  .bind (.op1 .fst rg) fun r =>
  .bind (.op1 .snd rg) fun gs =>
  .bind (Valence.stepInputProg Δ n G lev r gs) (start v)

theorem entry_wf {U V : Ty → Type} (Δ : ℕ) (a : U Data) (b : V Data) :
    Prog.Wf true [⟨Data,a,b⟩] (entry Δ U a) (entry Δ V b) := by
  unfold entry
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (Valence.wf_stepInputProg Δ (by simp) (by simp) (by simp) (by simp)
      List.mem_cons_self) fun x y => ?_
  exact (start_wf x y).weaken fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self

variable {s : Stage} {G : GraphData} {gs : GensData} {a b L : ℕ}

theorem input_length (h : G.ValidD s.Δ s.N) (gs : GensData) :
    let L := (ser Data (payload s G gs)).length
    s.N ≤ L ∧ gs.length ≤ L := by
  have vertices := serialized_tags (.list .nat) G.toList.reverse
  rw [List.length_reverse,Array.length_toList,h.size] at vertices
  have generators := serialized_tags Ty.perm gs
  have prod (a b : Ty) (x : a.denote) (y : b.denote) :
      (ser (.prod a b) (x,y)).length = (ser a x).length + (ser b y).length :=
    List.length_append
  simp only [payload,Data,Ty.graph,Ty.gens,prod,ser_array,ser_list,List.length_append]
  omega

def sectionBound (Δ : ℕ) := max 2 (Δ-1).factorial

theorem group_bound (h : LayeredD s.Δ s.N G [a,b] s.lev) :
    Groups.BoundedSections (sectionBound s.Δ) (s.group G) :=
  boundedSections_edge h (le_max_left _ _) (le_max_right _ _) _

def raw (s : Stage) (G : GraphData) (gs : GensData) : Machine.Output.denote :=
  labelData s.size (s.generators gs) s.window.1 (s.data G)

theorem output_eq (eq : gs.denote s.N = s.group G) :
    ser Machine.Output (raw s G gs) = s.result gs G := by
  unfold raw
  rw [labelData_spec (Stage.input eq)]
  rfl


/-- The same input length bounds both the vertex count and the length
of the generator list. The induced domain has at most D points. -/
def cost (Δ c d L : ℕ) : ℕ :=
  let D := Valence.domBound Δ L
  8 + Valence.inputCost Δ L L + (c*(D+1)^d + labelCost D (exponent (sectionBound Δ)))

theorem cost_poly (Δ c d : ℕ) : PolynomiallyBounded (cost Δ c d) := by
  unfold cost Valence.inputCost Valence.domBound Valence.subsCost Valence.indArrCost
    Valence.xSubCost labelCost entryCost Cut.sortCost
  dsimp only
  fun_prop

theorem run {c d : ℕ} (h : LayeredD s.Δ s.N G [a,b] s.lev)
    (good : gs.AllValid s.N) (eq : gs.denote s.N = s.group G)
    (bound : ∀ n, visitCost (sectionBound s.Δ) n ≤ c*(n+1)^d)
    (hn : s.N ≤ L) (hgs : gs.length ≤ L) :
    RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (entry s.Δ Ty.denote (payload s G gs)) (raw s G gs) (cost s.Δ c d L) := by
  let D := Valence.domBound s.Δ L
  have points : s.size ≤ D := by
    refine (Valence.domSize_le s.Δ s.lev s.N s.r).trans ?_
    unfold D Valence.domBound
    gcongr
  have generators : (s.generators gs).length ≤ D := by
    rw [Stage.generators,List.length_map]
    exact hgs.trans (Nat.le_add_right _ _)
  have build : Valence.inputCost s.Δ s.N gs.length ≤ Valence.inputCost s.Δ L L := by
    unfold Valence.inputCost Valence.subsCost Valence.indArrCost Valence.xSubCost
    gcongr
  obtain ⟨tr,exec,price⟩ := run_label_le (Stage.input eq) (Stage.bounded eq (group_bound h))
    (s.data G) points generators
  have sub : RunsWithin Ctx.empty (procedure.proc Ty.denote)
      (start Ty.denote (Valence.stepInput s.Δ s.N G s.lev s.r gs)) (raw s G gs)
      (c*(D+1)^d + labelCost D (exponent (sectionBound s.Δ))) := by
    refine ⟨tr,exec,?_,fun e _ => Empty.elim e.1⟩
    rw [Trace.cost_empty]
    exact price.trans (Nat.add_le_add_right ((bound s.size).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ points) _))) _)
  unfold entry
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (Valence.RunsWithin.stepInputProg h.valid.deg s.lev s.r good)
    exact sub
  case hc =>
    simp only [Prim.cost,Prim.eval,cost,payload,D]
    omega

end Placement.Layer

#print axioms Placement.Layer.run
