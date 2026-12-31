import CandidateProg
import ArgminGraph
import ComponentCalls

/-! # Connected canonization

For order zero or one we only have to sort the input rows.
For larger orders the minimum ranges over at most ΔN tables.
-/

namespace Placement

open GraphIso GraphIso.Graph Cost GraphIso.Sims Rooted Components Cslib

def connectedProg (Δ : ℕ) : ConnectedProgram := fun _ N G =>
  .bind (.op0 (.natLit 1)) fun one =>
  .bind (.op2 .natLt one N) fun large =>
  .ite large (.bind (candidatesProg Δ N G) argminGraphProg) (standardProg N G)

theorem wf_connectedProg (Δ : ℕ) : ConnectedWf (connectedProg Δ) := by
  intro U V Γ n m G H hn hg
  unfold connectedProg
  refine .bind (.prim _ .nil) fun _ _ =>
    .bind (.prim _ (by prog_wf)) fun _ _ =>
    .ite List.mem_cons_self
      (.bind (wf_candidatesProg Δ (by simp [hn]) (by simp [hg])) fun _ _ =>
        wf_argminGraphProg List.mem_cons_self)
      (wf_standardProg (by simp [hn]) (by simp [hg]))

theorem connectedRuns {Δ : ℕ} (hd : 2 ≤ Δ) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧ ConnectedRuns Δ (connectedProg Δ) cost := by
  obtain ⟨budget,poly,run⟩ := candidatesRuns hd
  refine ⟨fun n => budget n + argminGraphCost Δ n (Δ*n) + standardCost Δ n + 5,?_,?_⟩
  · have := standardCost_poly Δ
    unfold argminGraphCost
    fun_prop
  intro N G hg hc
  unfold connectedProg connectedForm
  by_cases small : N ≤ 1
  · rw [ite_eq_left small]
    apply RunsWithin.mono
    case h =>
      run_step (RunsWithin.prim _ _)
      run_step (RunsWithin.prim _ _)
      exact RunsWithin.ite_neg (decide_eq_false (Nat.not_lt.mpr small)) (run_standardProg hg)
    case hc => simp only [Prim.cost]; omega
  rw [ite_eq_right small]
  have len : (edgeForms Δ N G).length ≤ Δ*N := by
    rw [edgeForms,List.length_map]
    exact length_edgesB_le hg.deg
  have valid := fun K (h : K ∈ edgeForms Δ N G) => (candidate_spec hg hc hd h).1
  apply RunsWithin.mono
  case h =>
    run_step (RunsWithin.prim _ _)
    run_step (RunsWithin.prim _ _)
    apply RunsWithin.ite_pos (decide_eq_true (Nat.lt_of_not_ge small))
    run_step (run hg hc)
    exact (run_argminGraphProg valid).mono (argminGraphCost_mono Δ N len)
  case hc => simp only [Prim.cost]; omega

end Placement

#print axioms Placement.wf_connectedProg
#print axioms Placement.connectedRuns
