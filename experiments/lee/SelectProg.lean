import CombineProg
import LiftSolverVisit

/-! # A single recursive program for placement and transport

A false tag runs the selector. A true tag enters the string solver.
The machine tests only the window length. The fuel used in the
mathematical recursion serves to prove termination of this program.
-/

namespace Placement.Machine

open GraphIso Cost Programs Sims

variable {v : Ty → Type}

def selectProg (n : v .nat) (gs : v Ty.gens) (pts : v (.list .nat)) (x : v Ty.str) :
    Code v Ty.str :=
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (.op1 .length pts) fun m =>
  .bind (.op2 .natLt one m) fun big =>
  .ite big
    (.bind (cutProg n gs pts) (combineProg (solverEngine v) n pts x))
    (.ret x)

def runSelector (arg : v (Ty.inst Ty.unit)) : Code v B :=
  .bind (.op1 .fst arg) fun pair =>
  .bind (.op1 .fst pair) fun x =>
  .bind (.op1 .snd arg) fun wc =>
  .bind (.op1 .fst wc) fun w =>
  .bind (.op1 .fst w) fun pts =>
  .bind (.op1 .snd wc) fun coset =>
  .bind (.op1 .snd coset) fun group =>
  .bind (.op1 .fst group) fun n =>
  .bind (.op1 .snd group) fun gu =>
  .bind (.op1 .fst gu) fun gs =>
  .bind (selectProg n gs pts x) fun word =>
  .bind (.op0 .none) fun empty =>
  .op2 .pair empty word

def combined (U : Ty → Type) : U A → Code U B := dispatch runSelector

theorem combined_solver : CallsSolver (combined Ty.denote) := callsSolver_dispatch _

section Wf

variable {U V : Ty → Type} {Γ : WfCtx U V}

theorem wf_selectProg {n₁ : U .nat} {n₂ : V .nat} {p₁ : U (.list .nat)} {p₂ : V (.list .nat)}
    {x₁ : U Ty.str} {x₂ : V Ty.str} {g₁ : U Ty.gens} {g₂ : V Ty.gens}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨Ty.str,x₁,x₂⟩ ∈ Γ) :
    Prog.Wf true Γ (selectProg n₁ g₁ p₁ x₁) (selectProg n₂ g₂ p₂ x₂) := by
  unfold selectProg
  refine .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .ite List.mem_cons_self ?_ (.ret (by simp [hx]))
  exact .bind (wf_cutProg (by simp [hn]) (by simp [hg]) (by simp [hp])) fun _ _ =>
    wf_combineProg (solverEngine_wf U V) (by simp [hn]) (by simp [hp]) (by simp [hx])
      List.mem_cons_self

theorem wf_runSelector {a : U (Ty.inst Ty.unit)} {b : V (Ty.inst Ty.unit)}
    (h : ⟨Ty.inst Ty.unit,a,b⟩ ∈ Γ) :
    Prog.Wf true Γ (runSelector a) (runSelector b) := by
  unfold runSelector
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_selectProg (by simp) List.mem_cons_self (by simp) (by simp)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ => .prim _ (by prog_wf)

theorem combined_wf (U V : Ty → Type) (x : U A) (y : V A) :
    Prog.Wf true [⟨A,x,y⟩] (combined U x) (combined V y) := by
  unfold combined dispatch
  exact .bind (.prim _ (by prog_wf)) fun _ _ => .bind (.prim _ (by prog_wf)) fun _ _ =>
    .ite (by simp) (runSolver_wf List.mem_cons_self) (wf_runSelector List.mem_cons_self)

end Wf

variable {n c fuel : ℕ} {gs : GensData} {pts : List ℕ} {x z : StrData}

private theorem selector_arm {cost : ℕ}
    (h : RunsWithin ssCtx (combined Ty.denote) (selectProg n gs pts x) z cost) :
    RunsWithin ssCtx (combined Ty.denote) (combined Ty.denote (task n gs pts x))
      (none,z) (cost+15) := by
  unfold combined dispatch runSelector
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    apply RunsWithin.ite_false
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step h
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost]; omega

def unitCost (n c : ℕ) := solverBudget n c + cutCost n c + 300*n + 300

theorem unitCost_poly (c : ℕ) : Cslib.PolynomiallyBounded (fun n => unitCost n c) := by
  have := cutCost_poly c
  have hs := solverBudget_poly c
  unfold unitCost
  fun_prop

private theorem singleton_run (gs : GensData) (x : StrData) (small : pts.length ≤ 1) :
    RunsWithin ssCtx (combined Ty.denote) (combined Ty.denote (task n gs pts x))
      (none,x) (unitCost n c * 1) := by
  apply RunsWithin.mono
  case h =>
    apply selector_arm
    unfold selectProg
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.ite_neg (decide_eq_false (show ¬1 < pts.length by omega)) (RunsWithin.ret _)
  case hc => simp only [Prim.cost,Args.head_cons,unitCost,Nat.mul_one]; omega

private theorem split_run (hc : 1 ≤ c) (children : Children (combined Ty.denote) n c fuel (unitCost n c))
    (i : Input n gs pts) (short : gs.length ≤ n*n) (prim : Luks.PrimBounded (gs.denote n) c)
    (room : pts.length ≤ fuel+1) (big : 2 ≤ pts.length) (x : StrData) :
    let out := combine n (visit n fuel) (cut n gs pts) pts x
    RunsWithin ssCtx (combined Ty.denote) (combined Ty.denote (task n gs pts x))
      (none,out.word) (unitCost n c*out.calls) := by
  have pay : solverBudget n c + 200*n + 200 ≤ unitCost n c := by unfold unitCost; omega
  have branches := run_combine (uses_solver combined_solver hc) pay children i
    (cut_sound i big) (cut_small i big short prim) room prim x
  apply RunsWithin.mono
  case h =>
    apply selector_arm
    unfold selectProg
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    apply RunsWithin.ite_pos (decide_eq_true (show 1 < pts.length from big))
    run_step (cutProg_spec i big short prim)
    exact branches
  case hc =>
    have len : pts.length ≤ n := WinData.length_le i.valid
    simp only [Prim.cost,Args.head_cons,combine]
    rw [Nat.mul_add (unitCost n c) 1, Nat.mul_one]
    have price : cutCost n c + 300*n + 300 ≤ unitCost n c := by unfold unitCost; omega
    omega

/-- The same finite program works at every depth. Only the proof
uses the number of positions remaining in the current window. -/
theorem run_combined (n fuel : ℕ) (hc : 1 ≤ c) :
    Children (combined Ty.denote) n c fuel (unitCost n c) := by
  induction fuel with
  | zero =>
    intro gs pts _ _ _ room x
    simpa only [visit] using singleton_run (c := c) (n := n) (pts := pts) gs x (by omega)
  | succ fuel children =>
    intro gs pts i short prim room x
    simp only [visit]
    split
    next small => exact singleton_run gs x small
    next large => exact split_run hc children i short prim room (by omega) x

end Placement.Machine

#print axioms Placement.Machine.combined_wf
#print axioms Placement.Machine.run_combined
