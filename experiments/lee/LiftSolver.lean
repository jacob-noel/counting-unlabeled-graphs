import GraphIso.Solver.Luks

/-! # Sharing the recursive procedure with the string solver

The first input bit distinguishes a string isomorphism call from a
canonical placement. A solver call uses the first output component.
The tag, dispatch and projections cost nine additional steps per
recursive call. No operation of the group backend changes.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Solver GraphIso.Luks GraphIso.Sims

abbrev Job := Ty.prod .bool (Ty.inst Ty.unit)
abbrev Reply := Ty.prod (Ty.answer Ty.unit) Ty.str

abbrev TaskProg (v : Ty → Type) := Prog (groupSig Ty.unit) (Job,Reply) v
abbrev TaskBody := Job.denote → TaskProg Ty.denote Reply
abbrev SolverProg (v : Ty → Type) := Prog (groupSig Ty.unit) (Rec Ty.unit) v

variable {v : Ty → Type}

def solverCall (x : v (Ty.inst Ty.unit)) : TaskProg v (Ty.answer Ty.unit) :=
  .bind (.op0 (.boolLit true)) fun tag =>
  .bind (.op2 .pair tag x) fun i =>
  .bind (.recur i) fun ans => .op1 .fst ans

/-- Keep all local code and backend calls. Redirect recursive calls
to the solver branch of the joint procedure. -/
def liftSolver : {t : Ty} → SolverProg v t → TaskProg v t
  | _, .ret x => .ret x
  | _, .bind p k => .bind (liftSolver p) fun x => liftSolver (k x)
  | _, .prim p xs => .prim p xs
  | _, .ite tag p q => .ite tag (liftSolver p) (liftSolver q)
  | _, .caseOption x p q => .caseOption x (liftSolver p) fun a => liftSolver (q a)
  | _, .caseList l p q => .caseList l (liftSolver p) fun a r => liftSolver (q a r)
  | _, .foldList l init f => .foldList l init fun b a => liftSolver (f b a)
  | _, .loop x f => .loop x fun a => liftSolver (f a)
  | _, .recur x => solverCall x
  | _, .call op x => .call op x

def runSolver (x : v (Ty.inst Ty.unit)) : TaskProg v Reply :=
  .bind (liftSolver (luksBody Ty.unit v x)) fun ans =>
  .bind (.op0 (.nil (a := .nat))) fun l =>
  .bind (.op1 .arrayOfList l) fun str => .op2 .pair ans str

def dispatch (other : v (Ty.inst Ty.unit) → TaskProg v Reply) (i : v Job) :
    TaskProg v Reply :=
  .bind (.op1 .fst i) fun tag =>
  .bind (.op1 .snd i) fun x =>
  .ite tag (runSolver x) (other x)

/-- Only the solver arm of the joint procedure has to be specified. -/
def CallsSolver (body : TaskBody) : Prop :=
  ∀ x, ∃ other, body (true,x) = dispatch other (true,x)

theorem callsSolver_dispatch (other : (Ty.inst Ty.unit).denote → TaskProg Ty.denote Reply) :
    CallsSolver (dispatch other) := fun _ => ⟨other,rfl⟩

section Wf

variable {v₁ v₂ : Ty → Type} {Γ : WfCtx v₁ v₂}

theorem liftSolver_wf {r : Bool} {t : Ty} {p : SolverProg v₁ t} {q : SolverProg v₂ t}
    (wf : Prog.Wf r Γ p q) : Prog.Wf r Γ (liftSolver p) (liftSolver q) := by
  induction wf with
  | ret h => exact .ret h
  | bind _ _ a b => exact .bind a b
  | prim op h => exact .prim op h
  | ite h _ _ a b => exact .ite h a b
  | caseOption h _ _ a b => exact .caseOption h a b
  | caseList h _ _ a b => exact .caseList h a b
  | foldList h i _ a => exact .foldList h i a
  | loop h _ a => exact .loop h a
  | recur hr hx =>
    exact .bind (.prim _ .nil) fun _ _ =>
      .bind (.prim _ (.cons (.head _) (.cons (.tail _ hx) .nil))) fun _ _ =>
      .bind (.recur hr (.head _)) fun _ _ =>
        .prim _ (.cons (.head _) .nil)
  | call op h => exact .call op h

theorem runSolver_wf {x : v₁ (Ty.inst Ty.unit)} {y : v₂ (Ty.inst Ty.unit)}
    (h : ⟨Ty.inst Ty.unit,x,y⟩ ∈ Γ) :
    Prog.Wf true Γ (runSolver x) (runSolver y) := by
  have wf := liftSolver_wf (luksBody_wf (D := Ty.unit) v₁ v₂ x y)
  exact .bind (wf.weaken fun a ha => List.mem_singleton.mp ha ▸ h) fun _ _ =>
    .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (.cons (.head _) .nil)) fun _ _ =>
      .prim _ (.cons (.tail _ (.tail _ (.head _))) (.cons (.head _) .nil))

end Wf

end Placement
