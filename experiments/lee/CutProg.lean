import CutProgBranch

/-! # Compiling the window split

The program charges the orbit search and both sorting passes on every
invocation. In the transitive case it also pays for the maximal block
system, its kernel and all coset representatives. The value and cost
theorems hold inside any enclosing recursive procedure.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Programs GraphIso.Sims GraphIso.Luks Cut

variable {rec : Ty × Ty} {var : Ty → Type}

private def chooseProg (n : var .nat) (gs : var Ty.gens) (pts : var (.list .nat))
    (G : var (Ty.group .unit)) (os : var (.list (.list .nat))) :
    Prog (groupSig .unit) rec var outputTy :=
  .bind (.op1 .length os) fun count =>
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (.op2 .natLt one count) fun many =>
  .ite many (orbitProg n gs os) (transitiveProg n gs pts G)

def cutProg (n : var .nat) (gs : var Ty.gens) (pts : var (.list .nat)) :
    Prog (groupSig .unit) rec var outputTy :=
  .bind (.op0 .unit) fun unit =>
  .bind (.op2 .pair gs unit) fun gu =>
  .bind (.op2 .pair n gu) fun G =>
  .bind (mkWindow n pts) fun w =>
  .bind (.op2 .pair G w) fun arg =>
  .bind (Prog.call (S := groupSig .unit) GroupOp.orbits arg) fun os =>
  .bind (orderProg os) fun sorted =>
  chooseProg n gs pts G sorted

section Wf

variable {v w : Ty → Type} {r : Bool} {Γ : WfCtx v w}
    {n₁ : v .nat} {n₂ : w .nat} {g₁ : v Ty.gens} {g₂ : w Ty.gens}
    {p₁ : v (.list .nat)} {p₂ : w (.list .nat)}

private theorem wf_chooseProg {G₁ : v (Ty.group .unit)} {G₂ : w (Ty.group .unit)}
    {o₁ : v (.list (.list .nat))} {o₂ : w (.list (.list .nat))}
    (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) (hG : ⟨Ty.group .unit,G₁,G₂⟩ ∈ Γ)
    (ho : ⟨.list (.list .nat),o₁,o₂⟩ ∈ Γ) :
    Prog.Wf (rec := rec) r Γ (chooseProg n₁ g₁ p₁ G₁ o₁) (chooseProg n₂ g₂ p₂ G₂ o₂) := by
  refine .bind (.prim _ (.cons ho .nil)) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp) .nil))) fun _ _ =>
    .ite List.mem_cons_self ?_ ?_
  · exact wf_orbitProg (by simp [hn]) (by simp [hg]) (by simp [ho])
  · exact wf_transitiveProg (by simp [hn]) (by simp [hg]) (by simp [hp]) (by simp [hG])

theorem wf_cutProg (hn : ⟨.nat,n₁,n₂⟩ ∈ Γ) (hg : ⟨Ty.gens,g₁,g₂⟩ ∈ Γ)
    (hp : ⟨.list .nat,p₁,p₂⟩ ∈ Γ) :
    Prog.Wf (rec := rec) r Γ (cutProg n₁ g₁ p₁) (cutProg n₂ g₂ p₂) := by
  refine .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hg]) (.cons (by simp) .nil))) fun _ _ =>
    .bind (.prim _ (.cons (by simp [hn]) (.cons (by simp) .nil))) fun _ _ =>
    .bind (wf_mkWindow (by simp [hn]) (by simp [hp])) fun _ _ =>
    .bind (.prim _ (.cons (by simp) (.cons (by simp) .nil))) fun _ _ =>
    .bind (.call _ List.mem_cons_self) fun _ _ =>
    .bind (wf_orderProg List.mem_cons_self) fun _ _ => ?_
  exact wf_chooseProg (by simp [hn]) (by simp [hg]) (by simp [hp]) (by simp) (by simp)

end Wf

variable {a b : Ty} {body : a.denote → Prog (groupSig .unit) (a,b) Ty.denote b}
    {n c : ℕ} {gs : GensData} {pts : List ℕ}

private theorem choose_run (B : LuksBounds ssCtx ssDV n (n*n) (n^c) (gs.denote n))
    (i : Input n gs pts) (big : 2 ≤ pts.length) (short : gs.length ≤ n*n)
    (prim : PrimBounded (gs.denote n) c) :
    RunsWithin ssCtx body (chooseProg n gs pts (n,gs,()) (orbitParts n gs pts))
      (output (cut n gs pts)) (branchCost B + 3*n + 11) := by
  have part := orbitParts_spec i.valid i.good i.inv
  have len : (orbitParts n gs pts).length ≤ n :=
    (bounds i.valid ⟨part.1,fun o ho => (part.2 o ho).1⟩).1
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    refine RunsWithin.mono (c := 1 + (branchCost B + (2*n+7))) ?_ le_rfl
    simp only [cut]
    split
    next many =>
      exact RunsWithin.ite_pos (decide_eq_true (show 1 < (orbitParts n gs pts).length from many))
        ((orbit_run n gs _).mono (Nat.le_add_left _ _))
    next few =>
      apply RunsWithin.ite_neg (decide_eq_false (show ¬ 1 < (orbitParts n gs pts).length from few))
      cases pts with
      | nil => simp at big
      | cons u rest =>
        have tr := orbitParts_transitive i.valid i.good i.inv (u := u) List.mem_cons_self (by omega)
        exact (transitive_run B i big short prim tr).mono (Nat.le_add_right _ _)
  case hc =>
    simp only [Prim.cost,Args.head_cons]
    omega

def cutCost (n c : ℕ) :=
  luksSimsQ n (n^c) + orderCost n + outerCost n + 10*n + 30

theorem cutProg_spec (i : Input n gs pts) (big : 2 ≤ pts.length) (short : gs.length ≤ n*n)
    (prim : PrimBounded (gs.denote n) c) :
    RunsWithin ssCtx body (cutProg n gs pts)
      ((cut n gs pts).gens,(cut n gs pts).reps,(cut n gs pts).parts) (cutCost n c) := by
  let B := ssLuksBounds n (n^c) (gs.denote n)
  have hpre : ssCtx.Pre GroupOp.orbits ((n,gs,()),WinData.ofPoints n pts) :=
    ⟨⟨i.good,trivial⟩,i.valid,i.inv⟩
  have search := B.orbits gs () _ short le_rfl hpre
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.mkWindow n pts)
    run_step (RunsWithin.prim _ _)
    run_step ((RunsWithin.call (X := ssCtx) hpre).mono search)
    run_step (order_orbits i)
    exact choose_run B i big short prim
  case hc =>
    have small : pts.length ≤ n := WinData.length_le i.valid
    have unit : luksSimsQ n (n^c) =
        luksQ n (n*n) B.Borb B.Bge B.Bke B.Bgt B.sKe B.Bcr B.Bgen := rfl
    simp only [Prim.cost,cutCost,unit,branchCost,luksQ,luksNode]
    omega

theorem cutCost_poly (c : ℕ) : Cslib.PolynomiallyBounded (fun n => cutCost n c) := by
  have unit : Cslib.PolynomiallyBounded (fun n => luksSimsQ n (n^c)) := by
    refine Cslib.PolynomiallyBounded.mono_of_le ?_ (fun n => luksSimsQ_le n (n^c))
    fun_prop
  unfold cutCost orderCost outerCost sortCost
  fun_prop

end Placement

#print axioms Placement.wf_cutProg
#print axioms Placement.cutProg_spec
#print axioms Placement.cutCost_poly
