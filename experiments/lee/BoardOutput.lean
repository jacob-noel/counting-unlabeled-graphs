import LayerIO
import GraphForm
import GraphCounting.Wilf.DegreeReflectionMachine

/-! # From adjacency lists to the verifier's Boolean matrix

Use label order for both coordinates. The degree bound controls the
cost of testing a column label for membership in the current row.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost Programs
open GraphCounting.Wilf.Degrees.Reflection.Machine (board make make_eq)

def boardOutput {v : Ty → Type} (g : v Ty.graph) : Rooted.Code v (.list (.list .bool)) :=
  .bind (.op1 .arraySize g) fun n =>
  .bind (.op1 .range n) fun labels =>
  mapList labels fun i => mapList labels fun j => adjProg g i j

theorem wf_boardOutput {U V : Ty → Type} {Γ : WfCtx U V}
    {g : U Ty.graph} {h : V Ty.graph} (hg : ⟨Ty.graph,g,h⟩ ∈ Γ) :
    Prog.Wf true Γ (boardOutput g) (boardOutput h) := by
  unfold boardOutput mapList adjProg memProg anyList
  prog_wf

def boardOutputCost (Δ N : ℕ) := 1 + (N + 1 + (N * (N * (3*Δ + 5) + 5) + 2))

theorem boardOutputCost_poly (Δ : ℕ) : Cslib.PolynomiallyBounded (boardOutputCost Δ) := by
  unfold boardOutputCost
  fun_prop

variable {G : GraphData} {Δ N : ℕ}

private theorem rows_eq (hg : G.ValidD Δ N) :
    make N (adjB G) = board (G.toSimpleGraph N) := by
  classical
  apply make_eq
  intro i j
  rw [Bool.eq_iff_iff,adjB_iff,decide_eq_true_iff,toSimpleGraph_adj hg]

theorem run_boardOutput (hg : G.ValidD Δ N) :
    Rooted.Executes (boardOutput G) (board (G.toSimpleGraph N)) (boardOutputCost Δ N) := by
  have row (i : ℕ) : Rooted.Executes
      (mapList (a' := .nat) (b' := .bool) (List.range N) fun j => adjProg G i j)
      ((List.range N).map (adjB G i)) (N * (3*Δ + 5) + 2) := by
    have test (j : ℕ) := (Graph.RunsWithin.adjProg (X := Ctx.empty)
      (body := Machine.procedure.proc Ty.denote) G i j).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hg.deg i)) 2)
    refine (RunsWithin.mapList_le fun j _ => test j).mono ?_
    rw [List.length_range,add_assoc (3*Δ)]
  rw [← rows_eq hg]
  unfold boardOutput boardOutputCost make
  refine RunsWithin.bind (RunsWithin.prim_le hg.size le_rfl)
    (RunsWithin.bind (RunsWithin.prim _ _) ?_)
  refine (RunsWithin.mapList_le fun i _ => row i).mono ?_
  simp only [Prim.eval]
  rw [List.length_range,add_assoc (N * (3*Δ + 5))]

end Placement

#print axioms Placement.wf_boardOutput
#print axioms Placement.run_boardOutput
#print axioms Placement.boardOutputCost_poly
