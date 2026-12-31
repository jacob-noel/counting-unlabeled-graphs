import LayerCosts

/-! # Data passed between successive layer steps

The loop state contains only the graph and the current generators.
Each round uses the chosen labeling coset twice. Its transporter
determines the old coordinates and its generators supply the lift.
-/

namespace Placement.Rooted

open GraphIso Cost Programs GraphIso.Graph Machine

abbrev LoopState := Ty.prod Ty.graph Ty.gens
abbrev Code (v : Ty → Type) := Prog Signature.empty (A,B) v
abbrev Executes {t : Ty} (p : Code Ty.denote t) := RunsWithin Ctx.empty (procedure.proc Ty.denote) p

def State.pair (x : State) : LoopState.denote := (x.graph,x.gens)

variable {v : Ty → Type}

def initialProg (N a b : v .nat) (G : v Ty.graph) : Code v LoopState :=
  .bind (swapProg N a b) fun swap =>
  .bind (.op0 .nil) fun empty =>
  .bind (.op2 .cons swap empty) fun gens =>
  .op2 .pair G gens

def readTransport (N : v .nat) (answer : v (Ty.answer Ty.unit)) : Code v Ty.perm :=
  .caseOption answer (permOne N) fun c =>
  .bind (.op1 .fst c) fun t =>
  truncProg N t

def labelProg (Δ : ℕ) (N : v .nat) (G : v Ty.graph) (lev : v (.array .nat))
    (r : v .nat) (gs : v Ty.gens) : Code v (Ty.answer Ty.unit) :=
  .bind (.op2 .pair r gs) fun rg =>
  .bind (.op2 .pair lev rg) fun tail =>
  .bind (.op2 .pair G tail) fun rest =>
  .bind (.op2 .pair N rest) fun data =>
  .bind (Layer.entry Δ v data) fun result =>
  .op1 .snd result

section Wf

variable {U V : Ty → Type} {Γ : WfCtx U V} {n₁ : U .nat} {n₂ : V .nat}
    {G₁ : U Ty.graph} {G₂ : V Ty.graph} {l₁ : U (.array .nat)} {l₂ : V (.array .nat)}
    {r₁ : U .nat} {r₂ : V .nat} {g₁ : U Ty.gens} {g₂ : V Ty.gens}
    {x₁ : U (Ty.answer Ty.unit)} {x₂ : V (Ty.answer Ty.unit)}

theorem wf_initialProg {a b : U .nat} {c d : V .nat}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (ha : ⟨.nat,a,c⟩ ∈ Γ) (hb : ⟨.nat,b,d⟩ ∈ Γ)
    (hg : ⟨Ty.graph,G₁,G₂⟩ ∈ Γ) :
    Prog.Wf true Γ (initialProg n₁ a b G₁) (initialProg n₂ c d G₂) := by
  unfold initialProg
  refine .bind (wf_swapProg hn ha hb) fun _ _ => ?_
  prog_wf

theorem wf_readTransport (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hx : ⟨Ty.answer Ty.unit,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf true Γ (readTransport n₁ x₁) (readTransport n₂ x₂) := by
  unfold readTransport
  refine .caseOption hx (wf_permOne hn) fun _ _ => ?_
  unfold truncProg mapList
  prog_wf

theorem wf_labelProg (Δ : ℕ) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.graph,G₁,G₂⟩ ∈ Γ)
    (hl : ⟨.array .nat,l₁,l₂⟩ ∈ Γ) (hr : ⟨.nat,r₁,r₂⟩ ∈ Γ) (hs : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ) :
    Prog.Wf true Γ (labelProg Δ n₁ G₁ l₁ r₁ g₁) (labelProg Δ n₂ G₂ l₂ r₂ g₂) := by
  unfold labelProg
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun x y =>
    .bind ((Layer.entry_wf Δ x y).weaken ?_) fun _ _ => .prim _ (by prog_wf)
  exact fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self

theorem wf_lift (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.graph,G₁,G₂⟩ ∈ Γ)
    (hl : ⟨.array .nat,l₁,l₂⟩ ∈ Γ) (hr : ⟨.nat,r₁,r₂⟩ ∈ Γ) (hs : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hx : ⟨Ty.answer Ty.unit,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf (S := Signature.empty) (rec := (A,B)) true Γ
      (stepOutProg (D := Ty.unit) n₁ G₁ l₁ r₁ g₁ x₁) (stepOutProg n₂ G₂ l₂ r₂ g₂ x₂) := by
  unfold stepOutProg
  prog_wf

end Wf

theorem run_initialProg (N a b : ℕ) (G : GraphData) :
    Executes (initialProg N a b G) (initial N a b G).pair (10*N+8) := by
  unfold initialProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.swapProg N a b)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

variable {s : Stage} {x : State} {price : ℕ}

theorem run_labelProg (calls : Calls s x price) :
    Executes (labelProg s.Δ s.N x.graph s.lev s.r x.gens)
      (Layer.raw s x.graph x.gens).2 (price+5) := by
  unfold labelProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step calls.1
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

theorem run_readTransport (eq : x.gens.denote s.N = s.group x.graph) :
    Executes (readTransport s.N (Layer.raw s x.graph x.gens).2)
      (s.transporter x.gens x.graph) (11*s.N+12) := by
  unfold Layer.raw
  rw [labelData_spec (Stage.input eq)]
  unfold readTransport
  apply RunsWithin.mono
  case h =>
    run_with RunsWithin.caseOption_some _
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.truncProg s.N (s.labels x.gens x.graph).1
  case hc => simp only [Prim.cost]; omega

end Placement.Rooted
