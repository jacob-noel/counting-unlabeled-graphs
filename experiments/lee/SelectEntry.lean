import PassProg
import CutProgSort

/-! # Entry to the window selector

The public input uses the string solver's serialization. Before the
first recursive call we compress the supplied generators and sort the
point list. The cost of generating the group is charged on the whole
input list, which can be longer than the lists in recursive calls.
-/

namespace Placement.Machine

open GraphIso Cost Programs Sims Coherent

def selectEntry (var : Ty → Type) (data : var Solver.Ty.input) : Code var Ty.str :=
  .bind (.op1 .fst data) fun pair =>
  .bind (.op1 .fst pair) fun x =>
  .bind (.op1 .snd data) fun tail =>
  .bind (.op1 .fst tail) fun w =>
  .bind (.op1 .fst w) fun pts =>
  .bind (.op1 .snd tail) fun rest =>
  .bind (.op1 .snd rest) fun ng =>
  .bind (.op1 .fst ng) fun n =>
  .bind (Prog.call (S := groupSig .unit) GroupOp.generate ng) fun group =>
  .bind (.op1 .snd group) fun gu =>
  .bind (.op1 .fst gu) fun gs =>
  .bind (sortProg cmpNatProg pts) fun sorted =>
  .bind (visitJob n gs sorted x) fun job =>
  .bind (.recur job) fun reply =>
  .op1 .snd reply

theorem selectEntry_wf {U V : Ty → Type} (x : U Solver.Ty.input) (y : V Solver.Ty.input) :
    Prog.Wf true [⟨Solver.Ty.input,x,y⟩] (selectEntry U x) (selectEntry V y) := by
  unfold selectEntry
  refine .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.call _ (.tail _ List.mem_cons_self)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .bind (wf_sortProg wfCmp_cmpNat (by simp)) fun _ _ =>
    .bind (wf_job (by simp) (by simp) List.mem_cons_self (by simp)) fun _ _ =>
    .bind (.recur rfl List.mem_cons_self) fun _ _ =>
    .prim _ (by prog_wf)

/-- Both the domain size and the number of input generators are
bounded by the serialized length L. -/
def entryCost (L : ℕ) :=
  100*(L+1)^6 + 60*L*(L+1)^2 + Cut.sortCost L 5 + 9*L + 33

theorem entryCost_poly : Cslib.PolynomiallyBounded entryCost := by
  unfold entryCost Cut.sortCost
  fun_prop

theorem run_selectEntry {body : Body} {n L cost : ℕ} {gs : GensData} {pts : List ℕ}
    {x z : StrData} (i : Input n gs pts) (hn : n ≤ L) (hgs : gs.length ≤ L)
    (child : RunsWithin ssCtx body (body (task n (generateModel n gs) (ordered pts) x))
      (none,z) cost) :
    RunsWithin ssCtx body
      (selectEntry Ty.denote (request n gs (WinData.ofPoints n pts) x x)) z
      (cost + entryCost L) := by
  have valid : ssCtx.Pre GroupOp.generate (n,gs) := i.good
  have generate : RunsWithin ssCtx body
      (Prog.call (S := groupSig .unit) GroupOp.generate (n,gs))
      (n,generateModel n gs,()) (genCost n gs.length + 2) := RunsWithin.call valid
  have sorted : RunsWithin ssCtx body (sortProg cmpNatProg pts)
      (ordered pts) (Cut.sortCost pts.length 5) :=
    Coherent.RunsWithin.sortProg (e := ord3) (fun _ _ => rfl)
      fun j _ k => Coherent.RunsWithin.cmpNatProg j k
  unfold selectEntry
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
    run_step generate
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step sorted
    run_step (run_job (n := n) (generateModel n gs) (ordered pts) x)
    run_step (RunsWithin.recur child)
    exact RunsWithin.prim _ _
  case hc =>
    have len : pts.length ≤ L := (WinData.length_le i.valid).trans hn
    have search : genCost n gs.length ≤ 100*(L+1)^6 + 60*L*(L+1)^2 :=
      (genCost_le n gs.length).trans (by gcongr)
    have sort : Cut.sortCost pts.length 5 ≤ Cut.sortCost L 5 := by
      unfold Cut.sortCost
      gcongr
    simp only [Prim.cost,ordered,List.length_insertionSort,entryCost]
    omega

end Placement.Machine

#print axioms Placement.Machine.selectEntry_wf
#print axioms Placement.Machine.entryCost_poly
#print axioms Placement.Machine.run_selectEntry
