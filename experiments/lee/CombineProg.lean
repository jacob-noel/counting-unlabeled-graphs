import PassProg
import MinimumProg
import CutProg

/-! # Comparing all branches of a split

Each branch has a unit of its own in the call count. That unit covers
the shift, list operations and comparison, independently of which
branch eventually wins.
-/

namespace Placement.Machine

open GraphIso Cost Programs Sims

def combineProg {v : Ty → Type} (engine : Engine v) (n : v .nat) (pts : v (.list .nat))
    (x : v Ty.str) (pieces : v Cut.outputTy) : Code v Ty.str :=
  .bind (.op1 .fst pieces) fun ks =>
  .bind (.op1 .snd pieces) fun tail =>
  .bind (.op1 .fst tail) fun reps =>
  .bind (.op1 .snd tail) fun parts =>
  .bind (mapList reps (branchProg engine n ks parts x)) fun words =>
  minimumProg pts words

theorem wf_combineProg {U V : Ty → Type} {Γ : WfCtx U V} {e : Engine U} {f : Engine V}
    {n₁ : U .nat} {n₂ : V .nat} {p₁ : U (.list .nat)} {p₂ : V (.list .nat)}
    {x₁ : U Ty.str} {x₂ : V Ty.str} {s₁ : U Cut.outputTy} {s₂ : V Cut.outputTy}
    (eng : EngineWf e f) (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ)
    (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ) (hs : ⟨Cut.outputTy,s₁,s₂⟩ ∈ Γ) :
    Prog.Wf true Γ (combineProg e n₁ p₁ x₁ s₁) (combineProg f n₂ p₂ x₂ s₂) := by
  unfold combineProg
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_mapList (by simp) ?_) fun _ _ => wf_minimumProg (by simp [hp]) (List.Mem.head _)
  intro Γ' sub t u ht
  exact wf_branchProg eng (sub (by simp [hn])) (sub (by simp)) (sub (List.Mem.head _))
    (sub (by simp [hx])) ht

private theorem branch_total {n m unit : ℕ} (len : m ≤ n) (pay : 200*n+200 ≤ unit)
    (rs : List Result) :
    (rs.map fun a => 6*n+7 + unit*a.calls + 2).sum + rs.length + rs.length*(100*m+100) ≤
      unit*(rs.map fun a => 1+a.calls).sum := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul rs.length, Nat.mul_add unit (1+_), Nat.mul_add unit 1, Nat.mul_one]
    omega

theorem run_combine {body : Body} {engine : Engine Ty.denote} {gs : GensData}
    {n c fuel unit price : ℕ} {p : Pieces} {pts : List ℕ}
    (use : Uses body engine n c price) (pay : price + 200*n + 200 ≤ unit)
    (children : Children body n c fuel unit)
    (i : Input n gs pts) (sound : Sound n gs pts p) (small : Small n c p)
    (room : pts.length ≤ fuel+1) (prim : Luks.PrimBounded (gs.denote n) c) (x : StrData) :
    let rs := p.reps.map (branch n (visit n fuel) p x)
    RunsWithin ssCtx body (combineProg engine n pts x (p.gens,p.reps,p.parts))
      (chooseWord pts rs) (106 + unit*(rs.map fun a => 1+a.calls).sum) := by
  let f := branch n (visit n fuel) p x
  have branches := RunsWithin.mapList (a' := Ty.perm) (b' := Ty.str) (xs := p.reps)
    (F := fun r => (f r).word) (cf := fun r => 6*n+7 + unit*(f r).calls)
    (run_branch use (by omega) children sound small room prim x)
  have best := minimumProg_spec (X := ssCtx) (body := body) pts (p.reps.map f)
  rw [List.map_map] at best
  unfold combineProg
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step branches
    exact best
  case hc =>
    have total := branch_total (m := pts.length) (unit := unit) (WinData.length_le i.valid) (by omega) (p.reps.map f)
    simp only [Prim.cost,List.length_map,List.map_map,Function.comp_def,f] at total ⊢
    refine le_trans ?_ (Nat.add_le_add_left total 106)
    rw [show 106 = 1+1+1+1+1+1+100 from rfl]
    exact le_of_eq (by ac_rfl)

end Placement.Machine
