import AdvanceProg
import ArrangeProg
import StandardProg
import GraphIso.Valence.Algorithm

/-! # Canonical adjacency tables for all oriented root edges

Distances and the initial ordering are recomputed for each choice
of root. The fold uses the new endpoint indices 0 and 1.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost Programs Rooted Cslib

variable {v : Ty → Type}

def candidateProg (Δ : ℕ) (N : v .nat) (G : v Ty.graph)
    (e : v (.prod .nat .nat)) : Code v Ty.graph :=
  .bind (.op1 .fst e) fun a =>
  .bind (.op1 .snd e) fun b =>
  .bind (arrangeProg N G a b) fun data =>
  .bind (.op1 .fst data) fun lev =>
  .bind (.op1 .snd data) fun H =>
  .bind (.op0 (.natLit 0)) fun zero =>
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (formProg Δ N lev zero one H) fun K =>
  standardProg N K

def candidatesProg (Δ : ℕ) (N : v .nat) (G : v Ty.graph) : Code v (.list Ty.graph) :=
  .bind (Graph.edgesProg N G) fun es => mapList es (candidateProg Δ N G)

variable {U V : Ty → Type} {Γ : WfCtx U V} {n : U .nat} {m : V .nat}
    {X : U Ty.graph} {Y : V Ty.graph}

theorem wf_candidateProg (Δ : ℕ) {e : U (.prod .nat .nat)} {f : V (.prod .nat .nat)}
    (hn : ⟨.nat,n,m⟩ ∈ Γ) (hg : ⟨Ty.graph,X,Y⟩ ∈ Γ) (he : ⟨.prod .nat .nat,e,f⟩ ∈ Γ) :
    Prog.Wf true Γ (candidateProg Δ n X e) (candidateProg Δ m Y f) := by
  unfold candidateProg
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_arrangeProg (by simp [hn]) (by simp [hg]) (by simp) List.mem_cons_self) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (wf_formProg Δ (by simp [hn]) (by simp) (by simp) List.mem_cons_self (by simp))
      fun _ _ => wf_standardProg (by simp [hn]) List.mem_cons_self

theorem wf_candidatesProg (Δ : ℕ) (hn : ⟨.nat,n,m⟩ ∈ Γ) (hg : ⟨Ty.graph,X,Y⟩ ∈ Γ) :
    Prog.Wf true Γ (candidatesProg Δ n X) (candidatesProg Δ m Y) := by
  unfold candidatesProg
  refine .bind ?_ fun _ _ => wf_mapList List.mem_cons_self fun _ hΓ _ _ he =>
    wf_candidateProg Δ (hΓ (by simp [hn])) (hΓ (by simp [hg])) he
  unfold Graph.edgesProg
  prog_wf

variable {Δ : ℕ}

theorem candidateRuns (hd : 2 ≤ Δ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
    ∀ {N : ℕ} {G : GraphData} {a b}, G.ValidD Δ N → Conn N G → Adj G a b →
      Executes (candidateProg Δ N G (a,b)) (standard N (edgeForm Δ N G a b)) (cost N) := by
  obtain ⟨budget,poly,run⟩ := formRuns Δ
  refine ⟨fun n => arrangeCost Δ n + budget n + standardCost Δ n + 10,?_,?_⟩
  · have := arrangeCost_poly Δ
    have := standardCost_poly Δ
    fun_prop
  intro N G a b hg hc e
  obtain ⟨ha,hb,ne,hn⟩ := Rooted.endpoints hg e
  have h := arrange_layered (edge_layered hg hc hd e) ha hb ne
  unfold candidateProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run_arrangeProg hg hc hd e)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run h (show 0 < N by omega) hn (by decide))
    exact run_standardProg (edge_spec hg hc hd e).1
  case hc => simp only [Prim.cost]; omega

theorem candidatesRuns (hd : 2 ≤ Δ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
    ∀ {N : ℕ} {G : GraphData}, G.ValidD Δ N → Conn N G →
      Executes (candidatesProg Δ N G) (edgeForms Δ N G) (cost N) := by
  obtain ⟨budget,poly,run⟩ := candidateRuns hd
  refine ⟨fun n => (3*Δ+3)*n + 2 + (Δ*n * (budget n + 3) + 2),by fun_prop,?_⟩
  intro N G hg hc
  unfold candidatesProg
  run_step (Valence.RunsWithin.edgesProg (n := N) hg.deg)
  refine (RunsWithin.mapList_le (a' := .prod .nat .nat) (b' := Ty.graph)
    (F := fun e => standard N (edgeForm Δ N G e.1 e.2)) (c := budget N)
    (fun _ he => run hg hc (mem_edgesB.mp he).2)).mono ?_
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (length_edgesB_le hg.deg)) le_rfl

end Placement

#print axioms Placement.wf_candidatesProg
#print axioms Placement.candidatesRuns
