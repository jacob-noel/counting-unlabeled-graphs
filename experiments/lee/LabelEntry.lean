import SelectEntry
import LiftSolverVisit

/-! # Selecting the word and recovering its labeling coset

After the placement call the original window and group are reused.
Putting the selected word first in the next request gives the stabilizer
in the selected coordinates. This final call is charged on the original
generator list, before compression.
-/

namespace Placement.Machine

open GraphIso Cost Sims

def labelEntry (var : Ty → Type) (data : var Solver.Ty.input) :
    Code var (.prod Ty.str (Ty.answer .unit)) :=
  .bind (selectEntry var data) fun c =>
  .bind (.op1 .fst data) fun pair =>
  .bind (.op1 .fst pair) fun x =>
  .bind (.op1 .snd data) fun tail =>
  .bind (.op2 .pair c x) fun words =>
  .bind (.op2 .pair words tail) fun query =>
  .bind (solverEngine var query) fun answer =>
  .op2 .pair c answer

theorem labelEntry_wf {U V : Ty → Type} (x : U Solver.Ty.input) (y : V Solver.Ty.input) :
    Prog.Wf true [⟨Solver.Ty.input,x,y⟩] (labelEntry U x) (labelEntry V y) := by
  unfold labelEntry
  refine .bind (selectEntry_wf x y) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (solverEngine_wf U V List.mem_cons_self) fun _ _ =>
    .prim _ (by prog_wf)

def labelCost (L e : ℕ) :=
  entryCost L + 10 * (6640 * (L+1)^(3*e+5) + 60 * L * (L+1)^2) + 6

theorem labelCost_poly (e : ℕ) : Cslib.PolynomiallyBounded (fun L => labelCost L e) := by
  unfold labelCost
  have := entryCost_poly
  fun_prop

theorem run_labelEntry {body : Body} {n L cost e : ℕ} {gs : GensData} {pts : List ℕ}
    {x z : StrData} (i : Input n gs pts) (hn : n ≤ L) (hgs : gs.length ≤ L)
    (arm : CallsSolver body) (prim : Luks.PrimBounded (gs.denote n) e) (he : 1 ≤ e)
    (child : RunsWithin ssCtx body (body (task n (generateModel n gs) (ordered pts) x))
      (none,z) cost) :
    RunsWithin ssCtx body
      (labelEntry Ty.denote (request n gs (WinData.ofPoints n pts) x x))
      (z, solve n gs (WinData.ofPoints n pts) z x) (cost + labelCost L e) := by
  have limit : luksSimsCost n gs.length (WinData.ofPoints n pts).1.length e ≤
      6640 * (L+1)^(3*e+5) + 60 * L * (L+1)^2 :=
    (luksSimsCost_le_pow he (WinData.length_le i.valid)).trans (by gcongr)
  have recover := (liftSolver_entry arm prim i.valid i.good i.inv z x).mono
    (Nat.mul_le_mul_left 10 limit)
  unfold labelEntry
  apply RunsWithin.mono
  case h =>
    run_step (run_selectEntry i hn hgs child)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step recover
    exact RunsWithin.prim _ _
  case hc => simp only [Prim.cost,labelCost]; omega

end Placement.Machine

#print axioms Placement.Machine.labelEntry_wf
#print axioms Placement.Machine.labelCost_poly
#print axioms Placement.Machine.run_labelEntry
