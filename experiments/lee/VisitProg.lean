import WindowSelector

/-! # Typed programs for recursive calls and transport

A job reuses the layout of Lee's string-isomorphism instance. The
Boolean tag distinguishes the two procedures. A placement job uses
the first string of the pair. Its reply carries a word in the second
field, leaving the first field for the string solver.
-/

namespace Placement.Machine

open GraphIso Cost Programs Sims

abbrev A := Ty.prod .bool (Ty.inst Ty.unit)
abbrev B := Ty.prod (Ty.answer Ty.unit) Ty.str
abbrev State := Ty.prod Ty.str Ty.gens
abbrev Code (var : Ty → Type) := Prog (groupSig Ty.unit) (A,B) var
abbrev Body := A.denote → Code Ty.denote B
abbrev Engine (var : Ty → Type) := var Solver.Ty.input → Code var (Ty.answer Ty.unit)

variable {var : Ty → Type}

def task (n : ℕ) (gs : GensData) (pts : List ℕ) (x : StrData) : A.denote :=
  (false,(x,x),WinData.ofPoints n pts,PermData.one n,n,gs,())

def visitJob (n : var .nat) (gs : var Ty.gens) (pts : var (.list .nat)) (x : var Ty.str) :
    Code var A :=
  .bind (.op0 .unit) fun unit =>
  .bind (.op2 .pair gs unit) fun gu =>
  .bind (.op2 .pair n gu) fun group =>
  .bind (permOne n) fun id =>
  .bind (.op2 .pair id group) fun coset =>
  .bind (mkWindow n pts) fun w =>
  .bind (.op2 .pair w coset) fun wc =>
  .bind (.op2 .pair x x) fun pair =>
  .bind (.op2 .pair pair wc) fun inst =>
  .bind (.op0 (.boolLit false)) fun tag =>
  .op2 .pair tag inst

def shift (x : var Ty.str) (r : var Ty.perm) : Code var Ty.str :=
  .bind (.op1 .fst r) fun f => mapArray f fun j => .op2 .arrayGet x j

def lookup (engine : Engine var) (n : var .nat) (gs : var Ty.gens) (pts : var (.list .nat))
    (z x : var Ty.str) : Code var (Ty.answer Ty.unit) :=
  .bind (.op2 .pair n gs) fun ng =>
  .bind (permOne n) fun id =>
  .bind (.op2 .pair id ng) fun tail =>
  .bind (mkWindow n pts) fun w =>
  .bind (.op2 .pair w tail) fun rest =>
  .bind (.op2 .pair z x) fun pair =>
  .bind (.op2 .pair pair rest) engine

def stepProg (engine : Engine var) (n : var .nat) (acc : var State) (pts : var (.list .nat)) :
    Code var State :=
  .bind (.op1 .fst acc) fun x =>
  .bind (.op1 .snd acc) fun gs =>
  .bind (visitJob n gs pts x) fun job =>
  .bind (.recur job) fun reply =>
  .bind (.op1 .snd reply) fun z =>
  .bind (lookup engine n gs pts z x) fun answer =>
  .caseOption answer (.ret acc) fun coset =>
    .bind (.op1 .fst coset) fun t =>
    .bind (.op1 .snd coset) fun group =>
    .bind (.op1 .snd group) fun gu =>
    .bind (.op1 .fst gu) fun H =>
    .bind (shift x t) fun moved =>
    .op2 .pair moved H

variable {body : Body} {n : ℕ} {r : PermData}

theorem run_shift (x : StrData) (hr : r.Valid n) :
    RunsWithin ssCtx body (shift x r) (x.comp r) (6*n+5) := by
  have step : RunsWithin ssCtx body
      (Programs.mapArray (a' := .nat) (b' := .nat) r.1 fun j => .op2 .arrayGet x j)
      (amap (get x) r.1) (n*(1+5)+4) := by
    rw [← hr.size_fwd]
    exact RunsWithin.mapArray fun _ _ => RunsWithin.prim_le rfl le_rfl
  exact RunsWithin.bind_le (RunsWithin.prim _ _) step (by simp [Prim.cost]; omega)

theorem run_job (gs : GensData) (pts : List ℕ) (x : StrData) :
    RunsWithin ssCtx body (visitJob n gs pts x) (task n gs pts x) (4*n + 5*pts.length + 19) := by
  unfold visitJob
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.permOne n)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mkWindow n pts)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

def Uses (body : Body) (engine : Engine Ty.denote) (n c price : ℕ) : Prop :=
  ∀ {gs pts}, Input n gs pts → gs.length ≤ n*n → Luks.PrimBounded (gs.denote n) c →
    ∀ z x, let w := WinData.ofPoints n pts
      RunsWithin ssCtx body (engine (request n gs w z x)) (solve n gs w z x) price

variable {engine : Engine Ty.denote} {gs : GensData} {pts : List ℕ} {c price : ℕ}

theorem run_lookup (use : Uses body engine n c price) (i : Input n gs pts)
    (short : gs.length ≤ n*n) (prim : Luks.PrimBounded (gs.denote n) c) (z x : StrData) :
    RunsWithin ssCtx body (lookup engine n gs pts z x) (solve n gs (WinData.ofPoints n pts) z x)
      (4*n + 5*pts.length + 15 + price) := by
  unfold lookup
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.permOne n)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mkWindow n pts)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact use i short prim z x
  case hc => simp only [Prim.cost]; omega

def advance (n : ℕ) (gs : GensData) (pts : List ℕ) (x z : StrData) : State.denote :=
  let a := transport n gs pts z x
  (x.comp a.1,a.2)

theorem run_stepProg (use : Uses body engine n c price) (i : Input n gs pts)
    (short : gs.length ≤ n*n) (prim : Luks.PrimBounded (gs.denote n) c)
    {x z : StrData} {k : ℕ} (attained : Realized n gs x z)
    (child : RunsWithin ssCtx body (body (task n gs pts x)) (none,z) k) :
    RunsWithin ssCtx body (stepProg engine n (x,gs) pts)
      (advance n gs pts x z) (k + price + 24*n + 50) := by
  obtain ⟨s,hs,action⟩ := attained.acts
  have ok := transport_answer (c := z) (x := x) i.valid i.good i.inv ⟨s,hs,fun v _ => action v⟩
  have mv := attained.move i
  have call := (run_lookup use i short prim z x).of_eq ok
  have len : pts.length ≤ n := WinData.length_le i.valid
  unfold stepProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run_job gs pts x)
    run_step (RunsWithin.recur child)
    run_step (RunsWithin.prim _ _)
    run_step call
    run_with RunsWithin.caseOption_some _
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (run_shift x mv.valid)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega


section WellFormed
variable {U V : Ty → Type} {Γ : WfCtx U V} {n₁ : U .nat} {n₂ : V .nat}
    {p₁ : U (.list .nat)} {p₂ : V (.list .nat)} {x₁ : U Ty.str} {x₂ : V Ty.str}
    {e₁ : Engine U} {e₂ : Engine V}

def EngineWf (e₁ : Engine U) (e₂ : Engine V) : Prop :=
  ∀ {Γ : WfCtx U V} {a b}, ⟨Solver.Ty.input,a,b⟩ ∈ Γ → Prog.Wf true Γ (e₁ a) (e₂ b)

theorem wf_job {g₁ : U Ty.gens} {g₂ : V Ty.gens} (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ)
    (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ) (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf true Γ (visitJob n₁ g₁ p₁ x₁) (visitJob n₂ g₂ p₂ x₂) := by
  unfold visitJob
  refine .bind (.prim _ .nil) fun _ _ => .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ => .bind (wf_permOne (by simp [hn])) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_mkWindow (by simp [hn]) (by simp [hp])) fun _ _ => ?_
  prog_wf

theorem wf_shift {t₁ : U Ty.perm} {t₂ : V Ty.perm} (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ)
    (ht : ⟨Ty.perm,t₁,t₂⟩ ∈ Γ) : Prog.Wf true Γ (shift x₁ t₁) (shift x₂ t₂) := by
  unfold shift mapArray mapList
  prog_wf

theorem wf_lookup {g₁ : U Ty.gens} {g₂ : V Ty.gens} {z₁ : U Ty.str} {z₂ : V Ty.str}
    (e : EngineWf e₁ e₂) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) (hz : ⟨Ty.str,z₁,z₂⟩ ∈ Γ) (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf true Γ (lookup e₁ n₁ g₁ p₁ z₁ x₁) (lookup e₂ n₂ g₂ p₂ z₂ x₂) := by
  unfold lookup
  exact .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_permOne (by simp [hn])) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_mkWindow (by simp [hn]) (by simp [hp])) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ => e (List.Mem.head _)

theorem wf_stepProg {a₁ : U State} {a₂ : V State}
    (e : EngineWf e₁ e₂) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (ha : ⟨State,a₁,a₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf true Γ (stepProg e₁ n₁ a₁ p₁) (stepProg e₂ n₂ a₂ p₂) := by
  unfold stepProg
  refine .bind (.prim _ (by prog_wf)) fun _ _ => .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_job (by simp [hn]) (List.Mem.head _) (by simp [hp]) (by simp)) fun _ _ =>
    .bind (.recur rfl (List.Mem.head _)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_lookup e (by simp [hn]) (by simp) (by simp [hp]) (List.Mem.head _) (by simp))
      fun _ _ => ?_
  unfold shift mapArray mapList
  prog_wf

end WellFormed
end Placement.Machine
