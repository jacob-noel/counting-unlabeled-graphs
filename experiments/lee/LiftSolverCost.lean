import LiftSolver

/-! # Cost of calls to the solver arm

Each recursive invocation uses two primitives to pack its request,
three steps to inspect the tag, three primitives to pad its answer
and one projection. The nine extra steps can be charged to the
original recursive call, whose own cost is one.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Luks GraphIso.Sims

namespace Lift

variable {body : TaskBody}

private theorem solver_arm (arm : CallsSolver body) {x : (Ty.inst Ty.unit).denote}
    {a : AnswerData Ty.unit} {c : ℕ}
    (run : RunsWithin ssCtx body (liftSolver (luksBody Ty.unit Ty.denote x)) a c) :
    RunsWithin ssCtx body (body (true,x)) (a,#[]) (6+c) := by
  obtain ⟨other,eq⟩ := arm x
  rw [eq]
  unfold dispatch runSolver
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    apply RunsWithin.ite_true
    run_step run
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    exact RunsWithin.prim _ _
  case hc =>
    simp only [Prim.cost,Args.head_cons,Prim.eval,List.length_nil]
    omega

private theorem solver_call (arm : CallsSolver body) {x : (Ty.inst Ty.unit).denote}
    {a : AnswerData Ty.unit} {c : ℕ}
    (run : RunsWithin ssCtx body (liftSolver (luksBody Ty.unit Ty.denote x)) a c) :
    RunsWithin ssCtx body (solverCall x) a (10+c) := by
  unfold solverCall
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.recur (solver_arm arm run))
    exact RunsWithin.prim _ _
  case hc =>
    simp only [Prim.cost]
    omega

private abbrev original := luksBody Ty.unit Ty.denote

/-- The inductive statement holds for every result type and every
intermediate program. -/
private def Simulates (body : TaskBody) (fuel : ℕ) : Prop :=
  ∀ {t : Ty} (p : SolverProg Ty.denote t) (r : t.denote) (tr : Trace (groupSig Ty.unit)),
    Cost.eval ssCtx.O original fuel p = some (r,tr) →
    Trace.CallsSatisfy ssCtx.Pre tr →
    RunsWithin ssCtx body (liftSolver p) r (10 * Trace.cost ssCtx.B tr)

private theorem fold {a b : Ty} {fuel : ℕ} (ih : Simulates body fuel)
    (f : b.denote → a.denote → SolverProg Ty.denote b)
    (xs : List a.denote) (acc r : b.denote) (tr : Trace (groupSig Ty.unit))
    (run : foldRun (fun z x => Cost.eval ssCtx.O original fuel (f z x)) xs acc = some (r,tr))
    (pre : Trace.CallsSatisfy ssCtx.Pre tr) :
    RunsWithin ssCtx body (.foldList xs acc fun z x => liftSolver (f z x))
      r (10 * Trace.cost ssCtx.B tr) := by
  induction xs generalizing acc tr with
  | nil =>
    simp only [foldRun,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact RunsWithin.foldList_nil
  | cons x xs tail =>
    obtain ⟨_,h,rfl⟩ := consT_eq_some.mp run
    obtain ⟨acc',left,right,hf,ht,rfl⟩ := seqT_eq_some.mp h
    rw [Trace.CallsSatisfy.cons_local,Trace.CallsSatisfy.append] at pre
    refine (RunsWithin.foldList_cons (ih _ _ _ hf pre.1) (tail acc' right ht pre.2)).mono ?_
    simp only [Trace.cost_cons,Event.cost_local,Trace.cost_append]
    omega

private theorem simulate (arm : CallsSolver body) (fuel : ℕ) : Simulates body fuel := by
  induction fuel with
  | zero =>
    intro t p r tr h
    simp [Cost.eval] at h
  | succ fuel ih =>
    intro t p r tr run pre
    cases p with
    | ret x =>
      simp only [Cost.eval,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact RunsWithin.ret _
    | prim op xs =>
      simp only [Cost.eval,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      refine (RunsWithin.prim _ _).mono ?_
      simp only [Trace.cost_cons,Event.cost_local,Trace.cost_nil]
      omega
    | call op x =>
      simp only [Cost.eval,Option.some.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      have valid := pre ⟨op,x,ssCtx.O.run op x⟩ (by simp [Trace.calls])
      refine (RunsWithin.call valid).mono ?_
      simp only [Trace.cost_cons,Event.cost_call,Trace.cost_nil]
      omega
    | bind p k =>
      obtain ⟨v,tr₁,tr₂,hp,hk,rfl⟩ := seqT_eq_some.mp run
      rw [Trace.CallsSatisfy.append] at pre
      rw [Trace.cost_append,Nat.mul_add]
      exact RunsWithin.bind (ih p v tr₁ hp pre.1) (ih (k v) r tr₂ hk pre.2)
    | ite tag p q =>
      obtain ⟨tr',h,rfl⟩ := consT_eq_some.mp run
      have sub := ih (cond tag p q) r tr' h (Trace.CallsSatisfy.cons_local.mp pre)
      cases tag
      · refine (RunsWithin.ite_false sub).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
      · refine (RunsWithin.ite_true sub).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
    | caseOption o p q =>
      obtain ⟨tr',h,rfl⟩ := consT_eq_some.mp run
      rw [Trace.CallsSatisfy.cons_local] at pre
      cases o with
      | none =>
        refine (RunsWithin.caseOption_none (ih p r tr' h pre)).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
      | some x =>
        refine (RunsWithin.caseOption_some (ih (q x) r tr' h pre)).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
    | caseList l p q =>
      obtain ⟨tr',h,rfl⟩ := consT_eq_some.mp run
      rw [Trace.CallsSatisfy.cons_local] at pre
      cases l with
      | nil =>
        refine (RunsWithin.caseList_nil (ih p r tr' h pre)).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
      | cons x xs =>
        refine (RunsWithin.caseList_cons (ih (q x xs) r tr' h pre)).mono ?_
        simp only [Trace.cost_cons,Event.cost_local]
        omega
    | foldList l init f => exact fold ih f l init r tr run pre
    | loop s f =>
      obtain ⟨_,h,rfl⟩ := consT_eq_some.mp run
      obtain ⟨o,tr₁,tr₂,hs,ht,rfl⟩ := seqT_eq_some.mp h
      rw [Trace.CallsSatisfy.cons_local,Trace.CallsSatisfy.append] at pre
      have step := ih (f s) o tr₁ hs pre.1
      cases o with
      | none =>
        simp only [Option.some.injEq,Prod.mk.injEq] at ht
        obtain ⟨rfl,rfl⟩ := ht
        refine (RunsWithin.loop_none step).mono ?_
        simp only [Trace.cost_cons,Event.cost_local,Trace.cost_append,Trace.cost_nil]
        omega
      | some y =>
        have rest := ih (.loop y f) r tr₂ ht pre.2
        refine (RunsWithin.loop_some step rest).mono ?_
        simp only [Trace.cost_cons,Event.cost_local,Trace.cost_append]
        omega
    | recur x =>
      obtain ⟨tr',h,rfl⟩ := consT_eq_some.mp run
      have sub := ih (original x) r tr' h (Trace.CallsSatisfy.cons_local.mp pre)
      rw [Trace.cost_cons,Event.cost_local,Nat.mul_add,Nat.mul_one]
      exact solver_call arm sub

end Lift

/-- Every solver computation can be used inside the tagged procedure
at a cost of at most ten times its original budget. -/
theorem liftSolver_cost {body : TaskBody} (arm : CallsSolver body)
    {t : Ty} {p : SolverProg Ty.denote t} {r : t.denote} {c : ℕ}
    (run : RunsWithin ssCtx (luksBody Ty.unit Ty.denote) p r c) :
    RunsWithin ssCtx body (liftSolver p) r (10*c) := by
  obtain ⟨tr,⟨fuel,h⟩,charge,pre⟩ := run
  exact (Lift.simulate arm fuel p r tr h pre).mono (Nat.mul_le_mul_left _ charge)

end Placement

#print axioms Placement.liftSolver_cost
