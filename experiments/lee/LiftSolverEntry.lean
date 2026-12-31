import LiftSolverCost
import Transport

/-! # Calling string isomorphism inside canonical placement

The abstract backend and the concrete implementation agree on the
entire returned data, including the order of the generators. Thus the
tagged recursive procedure computes exactly the `solve` used by the
pure selection algorithm.
-/

namespace Placement

open GraphIso GraphIso.Cost GraphIso.Solver GraphIso.Luks GraphIso.Sims

variable {body : TaskBody} {n e : ℕ} {w : WinData} {gs : GensData}

/-- Lift the public solver entry with its full input-dependent budget.
There is no bound on the initial number of generators. -/
theorem liftSolver_entry (arm : CallsSolver body)
    (prim : PrimBounded (gs.denote n) e) (hw : w.Valid n)
    (good : gs.AllValid n) (inv : IsInvariant (gs.denote n) (w.denote n))
    (c x : StrData) :
    RunsWithin ssCtx body
      (liftSolver (solveEntry Ty.unit Ty.denote (request n gs w c x)))
      (solve n gs w c x) (10 * luksSimsCost n gs.length w.1.length e) := by
  obtain ⟨a,run,_,_⟩ :=
    luksEntry_spec (X := ssCtx) (DV := ssDV) (fun op i _ h => ssOracle_meets op i h)
      (fun _ _ _ h => h) (ssLuksBounds n (n^e) _) prim le_rfl hw
      (PermData.valid_one n) good inv (xy := (c,x))
  have eq : a = solve n gs w c x := by
    obtain ⟨tr,old,_,pre⟩ := run
    obtain ⟨_,closed,_⟩ := Runs.subst ssImpl_implements old pre
    obtain ⟨_,pure⟩ := solve_runs c x hw good inv
    exact (closed.unique pure).1
  subst a
  exact liftSolver_cost arm run

def solverBudget (n e : ℕ) :=
  10 * (6640 * (n+1)^(3*e+5) + 60 * (n*n) * (n+1)^2)

/-- A common polynomial bound for every subwindow and every compressed
generating list in degree n. -/
theorem liftSolver_poly (arm : CallsSolver body) (he : 1 ≤ e)
    (prim : PrimBounded (gs.denote n) e) (hw : w.Valid n)
    (good : gs.AllValid n) (inv : IsInvariant (gs.denote n) (w.denote n))
    (short : gs.length ≤ n*n) (c x : StrData) :
    RunsWithin ssCtx body
      (liftSolver (solveEntry Ty.unit Ty.denote (request n gs w c x)))
      (solve n gs w c x) (solverBudget n e) := by
  refine (liftSolver_entry arm prim hw good inv c x).mono (Nat.mul_le_mul_left 10 ?_)
  refine (luksSimsCost_le_pow he (WinData.length_le hw)).trans ?_
  gcongr

theorem solverBudget_poly (e : ℕ) : Cslib.PolynomiallyBounded (fun n => solverBudget n e) := by
  unfold solverBudget
  fun_prop

end Placement

#print axioms Placement.liftSolver_poly
#print axioms Placement.solverBudget_poly
