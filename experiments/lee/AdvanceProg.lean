import LayerIO
import NewOrderProg
import PlaceProg

/-! # Compiling the rooted recursion

One labeling call determines both the relabeling and the lifted generators.
The fold invariant identifies the entire machine state after each round.
-/

namespace Placement.Rooted

open GraphIso Cost Programs GraphIso.Graph Machine Cslib

variable {v : Ty → Type}

def advanceProg (Δ : ℕ) (N : v .nat) (lev : v (.array .nat)) (acc : v LoopState)
    (r : v .nat) : Code v LoopState :=
  .bind (.op1 .fst acc) fun G =>
  .bind (.op1 .snd acc) fun gs =>
  .bind (labelProg Δ N G lev r gs) fun ans =>
  .bind (readTransport N ans) fun t =>
  .bind (Stage.newOrderProg Δ N G lev r t) fun order =>
  .bind (Stage.placeProg N lev r t order) fun p =>
  .bind (relabelProg G p) fun H =>
  .bind (Graph.stepOutProg (D := Ty.unit) N H lev r gs ans) fun ks =>
  .op2 .pair H ks

variable {U V : Ty → Type} {Γ : WfCtx U V} {n : U .nat} {m : V .nat}
    {l : U (.array .nat)} {l' : V (.array .nat)}

theorem wf_advanceProg (Δ : ℕ) {x : U LoopState} {y : V LoopState}
    {i : U .nat} {j : V .nat} (hn : ⟨.nat,n,m⟩ ∈ Γ) (hl : ⟨.array .nat,l,l'⟩ ∈ Γ)
    (hx : ⟨LoopState,x,y⟩ ∈ Γ) (hi : ⟨.nat,i,j⟩ ∈ Γ) :
    Prog.Wf true Γ (advanceProg Δ n l x i) (advanceProg Δ m l' y j) := by
  unfold advanceProg
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_labelProg Δ (by simp [hn]) (by simp) (by simp [hl]) (by simp [hi])
      List.mem_cons_self) fun _ _ =>
    .bind (wf_readTransport (by simp [hn]) List.mem_cons_self) fun _ _ =>
    .bind (Stage.wf_newOrderProg Δ (by simp [hn]) (by simp) (by simp [hl])
      (by simp [hi]) List.mem_cons_self) fun _ _ =>
    .bind (Stage.wf_placeProg (by simp [hn]) (by simp [hl]) (by simp [hi]) (by simp)
      List.mem_cons_self) fun _ _ =>
    .bind (wf_relabelProg (by simp) List.mem_cons_self) fun _ _ =>
    .bind (wf_lift (by simp [hn]) List.mem_cons_self (by simp [hl]) (by simp [hi])
      (by simp) (by simp)) fun _ _ => .prim _ (by prog_wf)

def stepCost (Δ N price : ℕ) := 3*price + 11*N + 20 + Stage.newOrderCost Δ N + Stage.placeCost N

theorem run_advanceProg {s : Stage} {a b price : ℕ} {G : GraphData} {x : State}
    (h : Correct s a b G x) (calls : Calls s x price) :
    Executes (advanceProg s.Δ s.N s.lev x.pair s.r) (step s x).pair (stepCost s.Δ s.N price) := by
  unfold advanceProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run_labelProg calls)
    run_step (run_readTransport h.group)
    run_step (Stage.run_newOrderProg h.layered h.group)
    run_step (Stage.run_placeProg h.layered h.group)
    run_step calls.2.1
    run_step calls.2.2
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost,stepCost]; omega

def formProg (Δ : ℕ) (N : v .nat) (lev : v (.array .nat)) (a b : v .nat)
    (G : v Ty.graph) : Code v Ty.graph :=
  .bind (initialProg N a b G) fun init =>
  .bind (.op1 .range N) fun rs =>
  .bind (.foldList rs init (advanceProg Δ N lev)) fun out =>
  .op1 .fst out

theorem wf_formProg (Δ : ℕ) {a b : U .nat} {c d : V .nat} {G : U Ty.graph} {H : V Ty.graph}
    (hn : ⟨.nat,n,m⟩ ∈ Γ) (hl : ⟨.array .nat,l,l'⟩ ∈ Γ)
    (ha : ⟨.nat,a,c⟩ ∈ Γ) (hb : ⟨.nat,b,d⟩ ∈ Γ) (hg : ⟨Ty.graph,G,H⟩ ∈ Γ) :
    Prog.Wf true Γ (formProg Δ n l a b G) (formProg Δ m l' c d H) := by
  unfold formProg
  refine .bind (wf_initialProg hn ha hb hg) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.foldList List.mem_cons_self (by simp) fun _ _ _ _ =>
      wf_advanceProg Δ (by simp [hn]) (by simp [hl]) (by simp) (by simp)) fun _ _ =>
    .prim _ (by prog_wf)

theorem formRuns (Δ : ℕ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
    ∀ {N G a b lev}, LayeredD Δ N G [a,b] lev → a < N → b < N → a ≠ b →
      Executes (formProg Δ N lev a b G) (form N Δ lev a b G) (cost N) := by
  obtain ⟨budget,poly,calls⟩ := uniform_calls Δ
  refine ⟨fun n => n * (stepCost Δ n (budget n) + 1) + 11*n + 10,?_,?_⟩
  · have := Stage.newOrderCost_poly Δ
    have := Stage.placeCost_poly
    unfold stepCost
    fun_prop
  intro N G a b lev hg ha hb ne
  obtain ⟨out,loop,eq⟩ := Graph.RunsWithin.foldList_range_exists (X := Ctx.empty)
    (body := procedure.proc Ty.denote) (b' := LoopState) (f := advanceProg Δ N lev)
    (I := fun r acc => acc = (layers N Δ lev a b G r).pair) (c := stepCost Δ N (budget N))
    (fun r acc e => by
      subst acc
      exact ⟨_,run_advanceProg (layers_correct hg ha hb ne r) (calls hg ha hb ne r),rfl⟩)
    N 0 (initial N a b G).pair rfl
  rw [Nat.zero_add] at eq
  subst out
  rw [← List.range_eq_range'] at loop
  unfold formProg
  apply RunsWithin.mono
  case h =>
    run_step (run_initialProg N a b G)
    run_step (RunsWithin.prim _ _)
    run_step loop
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost,Args.head_cons]; omega

end Placement.Rooted

#print axioms Placement.Rooted.wf_formProg
#print axioms Placement.Rooted.formRuns
