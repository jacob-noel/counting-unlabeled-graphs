import GraphProg
import BoardInput
import BoardOutput

/-! # Running the graph program between the two matrix conversions -/

namespace Placement

open GraphIso GraphIso.Graph Cost Rooted Cslib
open GraphCounting.Wilf.Degrees.Reflection.Machine (board)
open scoped Classical

abbrev BoardTy := Ty.list (.list .bool)

def boardProg (Δ : ℕ) (v : Ty → Type) (B : v BoardTy) : Code v BoardTy :=
  .bind (boardInput B) fun g =>
  .bind (graphProg Δ v g) boardOutput

theorem wf_boardProg (Δ : ℕ) {U V : Ty → Type} {Γ : WfCtx U V}
    {B : U BoardTy} {C : V BoardTy} (hb : ⟨BoardTy,B,C⟩ ∈ Γ) :
    Prog.Wf true Γ (boardProg Δ U B) (boardProg Δ V C) :=
  .bind (wf_boardInput hb) fun _ _ =>
    .bind (wf_graphProg Δ List.mem_cons_self) fun _ _ => wf_boardOutput List.mem_cons_self

theorem boardRuns {Δ : ℕ} (hd : 2 ≤ Δ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), (∀ v, G.degree v ≤ Δ) →
      Executes (boardProg Δ Ty.denote (board G)) (board (simpleForm Δ G)) (cost n) := by
  obtain ⟨budget,poly,run⟩ := graphRuns hd
  refine ⟨fun n => boardInputCost n + (budget n + boardOutputCost Δ n),?_,?_⟩
  · have := boardInputCost_poly
    have := boardOutputCost_poly Δ
    fun_prop
  intro n G deg
  have valid := valid_ofSimpleGraph deg
  unfold boardProg
  run_step (run_boardInput G)
  run_step (run valid)
  exact run_boardOutput (graph_sound hd valid).1

end Placement

#print axioms Placement.boardRuns
