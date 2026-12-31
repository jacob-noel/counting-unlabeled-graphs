import VisitProg

/-! # Compiling a pass through all the parts of one branch

The fold carries the current word and generators. Its cost is at
most the actual call count times a common price per call.
-/

namespace Placement.Machine

open GraphIso Cost Programs Sims

variable {var : Ty → Type}

def branchProg (engine : Engine var) (n : var .nat) (gs : var Ty.gens)
    (bs : var (.list (.list .nat))) (x : var Ty.str) (r : var Ty.perm) : Code var Ty.str :=
  .bind (shift x r) fun y =>
  .bind (.op2 .pair y gs) fun init =>
  .bind (.foldList bs init (stepProg engine n)) fun result =>
  .op1 .fst result

theorem wf_branchProg {U V : Ty → Type} {Γ : WfCtx U V} {e : Engine U} {f : Engine V}
    {n₁ : U .nat} {n₂ : V .nat} {g₁ : U Ty.gens} {g₂ : V Ty.gens}
    {b₁ : U (.list (.list .nat))} {b₂ : V (.list (.list .nat))}
    {x₁ : U Ty.str} {x₂ : V Ty.str} {r₁ : U Ty.perm} {r₂ : V Ty.perm}
    (eng : EngineWf e f) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hb : ⟨.list (.list .nat),b₁,b₂⟩ ∈ Γ) (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ)
    (hr : ⟨Ty.perm,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (branchProg e n₁ g₁ b₁ x₁ r₁) (branchProg f n₂ g₂ b₂ x₂ r₂) := by
  unfold branchProg
  exact .bind (wf_shift hx hr) fun _ _ => .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.foldList (by simp [hb]) (List.Mem.head _) fun _ _ _ _ =>
      wf_stepProg eng (by simp [hn]) (List.Mem.head _) (by simp)) fun _ _ =>
      .prim _ (by prog_wf)

def Children (body : Body) (n c fuel unit : ℕ) : Prop :=
  ∀ {gs pts}, Input n gs pts → gs.length ≤ n*n → Luks.PrimBounded (gs.denote n) c →
    pts.length ≤ fuel → ∀ x, let out := visit n fuel gs pts x
      RunsWithin ssCtx body (body (task n gs pts x)) (none,out.word) (unit*out.calls)

variable {body : Body} {engine : Engine Ty.denote} {gs : GensData}
    {n c fuel unit price : ℕ} {bs : List (List ℕ)} {p : Pieces} {pts : List ℕ}

theorem run_pass (use : Uses body engine n c price) (pay : price + 24*n + 51 ≤ unit)
    (children : Children body n c fuel unit)
    (inputs : ∀ b ∈ bs, Input n gs b) (room : ∀ b ∈ bs, b.length ≤ fuel)
    (short : gs.length ≤ n*n) (prim : Luks.PrimBounded (gs.denote n) c) (x : StrData) :
    let out := pass n (visit n fuel) bs gs x
    ∃ hs : GensData, RunsWithin ssCtx body
      (.foldList (a := .list .nat) (b := State) bs (x,gs) (stepProg engine n))
      (out.word,hs) (unit*out.calls) := by
  induction bs generalizing gs x with
  | nil =>
    exact ⟨gs,by simp only [pass,Nat.mul_zero]; exact RunsWithin.foldList_nil⟩
  | cons b bs ih =>
    have i := inputs b List.mem_cons_self
    have len := room b List.mem_cons_self
    have first := visit_realizes len x i
    have a := first.move i
    have step := run_stepProg use i short prim first (children i short prim len x)
    obtain ⟨hs,tail⟩ := ih
      (fun t ht => (inputs t (List.mem_cons_of_mem _ ht)).restrict a.good a.sub)
      (fun t ht => room t (List.mem_cons_of_mem _ ht))
      a.short (fun H sub => prim H (sub.trans a.sub))
      (x.comp (transport n gs b (visit n fuel gs b x).word x).1)
    refine ⟨hs,(RunsWithin.foldList_cons step tail).mono ?_⟩
    simp only [pass,Nat.mul_add,Nat.mul_one]
    omega

theorem run_branch (use : Uses body engine n c price) (pay : price + 24*n + 51 ≤ unit)
    (children : Children body n c fuel unit)
    (sound : Sound n gs pts p) (small : Small n c p)
    (room : pts.length ≤ fuel+1) (prim : Luks.PrimBounded (gs.denote n) c)
    (x : StrData) (r : PermData) (hr : r ∈ p.reps) :
    let out := branch n (visit n fuel) p x r
    RunsWithin ssCtx body (branchProg engine n p.gens p.parts x r)
      out.word (6*n+7 + unit*out.calls) := by
  obtain ⟨hs,fold⟩ := run_pass use pay children sound.inputs
    (fun b hb => by have := sound.partition.shorter hb; omega) small.gens
    (fun H h => prim H (h.trans sound.sub)) (x.comp r)
  unfold branchProg branch
  apply RunsWithin.mono
  case h =>
    run_step (run_shift x (sound.rep _ hr))
    run_step (RunsWithin.prim _ _)
    run_step fold
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

end Placement.Machine
