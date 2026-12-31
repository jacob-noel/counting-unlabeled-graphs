import LiftSolverEntry
import VisitProg

/-! # The concrete transport engine for a recursive visit -/

namespace Placement.Machine

open GraphIso GraphIso.Cost GraphIso.Solver

def solverEngine (v : Ty → Type) : Engine v :=
  fun request => liftSolver (solveEntry Ty.unit v request)

theorem solverEngine_wf (U V : Ty → Type) :
    EngineWf (solverEngine U) (solverEngine V) := by
  intro Γ a b ab
  exact (liftSolver_wf (solveEntry_wf (D := Ty.unit) a b)).weaken
    fun _ h => List.mem_singleton.mp h ▸ ab

theorem uses_solver {body : Body} {n e : ℕ} (arm : CallsSolver body) (he : 1 ≤ e) :
    Uses body (solverEngine Ty.denote) n e (solverBudget n e) := by
  intro gs pts input short prim z x
  exact liftSolver_poly arm he prim input.valid input.good input.inv short z x

end Placement.Machine

#print axioms Placement.Machine.uses_solver
